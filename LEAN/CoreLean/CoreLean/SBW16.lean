module

public import CoreLean.SBW15

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the locality of `𝒵_□` and `𝒵'_□`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): `𝒵_□ = Z_□G'_□𝒬_□` and
`𝒵'_□ = Z_□G'^2_□𝒬_□` read the configuration on `□̃⁵`. In the formalisation `Z = a₀^{-2}(Δ'_𝖺 - Π_{Ω_D^□}Δ'_{𝖺,□})`
(`Zop`) is applied to functions vanishing outside `Ω_D^□` (`Gqaop_supp`): its first part by `DeltaS_S_loc`, its second
by `DeltaS_local_piD` for the local sequence.
* `piD_DeltaS_loc`, `Zop_loc`, `Z1_loc`, `Z2_loc`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  Transports LatticePaths SmallFieldDecay

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)

/-- `Π_CΔ'_𝖺(𝐔)` of a sequence reads the bonds near `C` and the averages. -/
lemma piD_DeltaS_loc (T : SeqDom) (C : Set (Site (SequenceAverages.N0 T)))
    (U U' : Config N (SequenceAverages.N0 T)) (hNear : ∀ i x, x ∈ nearD T C → U i x = U' i x)
    (hQp : Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U = Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U')
    (w : Site (SequenceAverages.N0 T) → Mat) :
    piD C (DeltaS T.toDomSeq U (Wf T U) w) = piD C (DeltaS T.toDomSeq U' (Wf T U') w) :=
  congrArg (fun A : Module.End ℂ (Site (SequenceAverages.N0 T) → Mat) => A w) (DeltaS_local_piD hNear hQp)

include hme heM in
/-- **`Z` reads `□̃⁵`** on functions vanishing outside `Ω_D^□`. -/
lemma Zop_loc {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hRMT : 2 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ≤
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ))
    (hnT : ∀ l, 4 * hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) + 4 ≤
      MultiscaleAverages.nn (hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mT
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).k l)
    (U U' : Config N (SequenceAverages.N0 S))
    (hUU : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = U' μ x) (w : Fine → Mat)
    (hw : ∀ x, x ∉ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM → w x = 0) :
    Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U w = Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U' w := by
  obtain ⟨hNear, -, hQp⟩ := cube_local_inputs hme heM hD hq he hRMT hnT U U' hUU
  rw [scalarCubeDir_univ hM hR hme heM hD hq] at hNear
  have hT : piD (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U) w) =
      piD (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U'
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U') w) :=
    piD_DeltaS_loc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U U' hNear hQp w
  have hS' := DeltaS_S_loc hme heM hD (by omega) hq hnn U U' hUU w hw
  unfold Zop
  rw [LinearMap.smul_apply, LinearMap.smul_apply, ZqL_apply, ZqL_apply]
  unfold Zq
  rw [hS', hT]

include hme heM in
/-- **`𝒵_□ = ZG_{a,□}𝒬_□` reads `□̃⁵`.** -/
lemma Z1_loc {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hRMT : 2 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ≤
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ))
    (hnT : ∀ l, 4 * hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) + 4 ≤
      MultiscaleAverages.nn (hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mT
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).k l)
    (U U' : Config N (SequenceAverages.N0 S))
    (hUU : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = U' μ x) :
    (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
        Q1op hG hM hR hme heM hD q U : Op) =
      Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U' * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U' *
        Q1op hG hM hR hme heM hD q U' := by
  refine LinearMap.ext fun ν => ?_
  simp only [Module.End.mul_apply]
  rw [Gqa_loc hme heM hD hq he hRMT hnT U U' hUU, Q1op_loc hme heM hD hG hq he hnn hRMT hnT U U' hUU]
  exact Zop_loc hme heM hD hq he hnn hRMT hnT U U' hUU _
    fun x hx => Gqaop_supp hM hR hme heM (inD_of_inDdir S hM hR hD hq) U' _ hx

include hme heM in
/-- **`𝒵'_□ = ZG_{a,□}²𝒬_□` reads `□̃⁵`.** -/
lemma Z2_loc {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hRMT : 2 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ≤
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ))
    (hnT : ∀ l, 4 * hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) + 4 ≤
      MultiscaleAverages.nn (hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mT
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).k l)
    (U U' : Config N (SequenceAverages.N0 S))
    (hUU : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = U' μ x) :
    (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
        Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Q1op hG hM hR hme heM hD q U : Op) =
      Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U' * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U' *
        Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U' * Q1op hG hM hR hme heM hD q U' := by
  refine LinearMap.ext fun ν => ?_
  simp only [Module.End.mul_apply]
  rw [Gqa_loc hme heM hD hq he hRMT hnT U U' hUU, Q1op_loc hme heM hD hG hq he hnn hRMT hnT U U' hUU]
  exact Zop_loc hme heM hD hq he hnn hRMT hnT U U' hUU _
    fun x hx => Gqaop_supp hM hR hme heM (inD_of_inDdir S hM hR hD hq) U' _ hx

end WalkFamilies
end CoreLean

end
