module

public import CoreLean.GWB3a
public import CoreLean.GWG1
public import CoreLean.SBW43
public import CoreLean.WalkCubeInputs
public import CoreLean.WalkLocalCUnif
public import CoreLean.WalkAS2

@[expose] public section

/-! # `lem:g-walks`: the family of `𝒢_□`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): the terms `𝒢_□ = D^*h_□G_□h_□` form a family of
walk terms with the walks `((□, 0))` on `𝔔_w`, sources (`1`-forms) to sources, given at the configurations small on `□̃⁹`
the cone conditions and the three units of the local sequence (holomorphy, `gwG_analyticAt`), the cone conditions at the
configuration and at its transform (covariance, `cube_cov_inputs`, `gwG_gauge`), and the block bound in `□̃⁴`; locality is
`gwG_locT`. The numbers of `gwG_HB_adm` do not depend on the cube (`gwA_cubeT`, `gwB_cubeT`, `gwGb_cubeT`).
* `gwA_cubeT`, `gwB_cubeT`, `gwGbE`, `gwGb_cubeT`, `gwG_family`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  CompressedInverse SmallFieldDecay SFBox

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Constants

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

include hq in
lemma gwA_cubeT (KoW CW' Koₜ Cₜ ε : ℝ) :
    gwA (cubeT hM hR hq hme heM) N KoW CW' Koₜ Cₜ ε = gwA S N KoW CW' Koₜ Cₜ ε := by
  unfold gwA
  rw [dsf1_congr (S' := S) rfl N, Cv_cubeT]
  rfl

include hq in
lemma gwB_cubeT (KoW CW' Koₜ Cₜ ε : ℝ) :
    gwB (cubeT hM hR hq hme heM) N KoW CW' Koₜ Cₜ ε = gwB S N KoW CW' Koₜ Cₜ ε := by
  unfold gwB
  rw [dsf1_congr (S' := S) rfl N, Cg_congr (S' := S) rfl]
  rfl

/-- **The number of the block bound of `𝒢_□`**, written with the sequence and `L^e = (L^{e-m'}L^{m'})`. -/
def gwGbE (S : SeqDom) (N e m' : ℕ) (Kh A B κ : ℝ) : ℝ :=
  4 * (4 * (4 * (2 * (SequenceAverages.a0 S * Real.sqrt N * B * Real.exp (2 * κ) * 2) * S.L *
      Real.exp (Real.log S.L / (((S.L ^ (e - m') * S.L ^ m' : ℕ)) : ℝ) + κ) +
    Kh * (Real.sqrt N * A * Real.exp (2 * κ) * 2)) * Real.exp (2 * κ))) / SequenceAverages.a0 S ^ 2

include hq in
lemma gwGb_cubeT (Kh A B κ : ℝ) : gwGb S (cubeT hM hR hq hme heM) N Kh A B κ = gwGbE S N e m' Kh A B κ := rfl

end Constants

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

/-- The inputs of holomorphy of `𝒢_□` at a configuration: the cone conditions and the three units of `cubeT`. -/
def GwIn {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) : Prop :=
  ConeHyp q U ∧
  IsUnit (ckern (piF0 hG (scalarCubeDir (S := S) hM hR hme heM hD q))
    (DeltaP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U 1)) ∧
  IsUnit (ckern (piB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG
      (scalarCubeDir (S := S) hM hR hme heM hD q))
    (Mop (Gp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True)
        (fun W => LogM (W : Mat)) U 1 (scalarCubeDir (S := S) hM hR hme heM hD q))
      (Qpseq (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U)
      (QpseqStar (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U))) ∧
  IsUnit (ckern (piF1 hG (scalarCubeDir (S := S) hM hR hme heM hD q))
    (DeltaAD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True)
      (fun W => LogM (W : Mat)) U 1 (scalarCubeDir (S := S) hM hR hme heM hD q)
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)).ne')))

open Classical in
/-- **The family of `𝒢_□ = D^*h_□G_□h_□`** with the radius `0`, sources (`1`-forms) to sources. -/
theorem gwG_family (G : GaugeGroup N) (hG : G.LieInput) (he : 2 ≤ e) (hm2 : 2 ≤ m')
    (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM) (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hmM : 2 ≤ S.mM)
    (RW : ℕ) {cw c b θ : ℝ} (hcw : cw ≤ c) (hb : 0 ≤ b) (hθ : 0 < θ)
    (hIn : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ → GwIn hme heM hD hG hq U)
    (hHB : ∀ (q : Cube S hM hR) (_ : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ →
      HasBlockBound (sourceKind1 (N := N) (S := S)) sourceKind U (gwG hG hM hR hme heM hD U q) (enl q 4) b 1 θ) :
    ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
      (∀ q, (ω q).cubes = [(q.1, 0)]) ∧
      IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw) b 1 θ ω
        (fun _ => b) (fun q => oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q.1) ∧
      ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
        IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
          oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q.1) Φ
          (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
            oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q Φ) := by
  have hn1 : ∀ U (f : Form1 N (SequenceAverages.N0 S)) y, 0 ≤ (sourceKind1 (N := N) (S := S)).blk U f y :=
    fun U f y => (sourceKind1_isBlockNorm (N := N) (S := S)).nonneg U f y
  refine one_cube_family_gen G 0 (Nat.zero_le _) sourceKind1 sourceKind cw b 1 θ hb hθ hn1
    (hb_zero _ _ source_zero hn1 hb 1 θ) (fun u => funext fun x => by simp [sourceKind, Ad]) _ ?_ ?_ ?_ ?_
  · intro q hq U U' hUU
    exact gwG_locT hme heM hD hG hq he (cubeT_RM hme heM hD hq he) (cubeT_nT hme heM hD hq hm2) U U' hUU
  · intro q hq U v hΦ f
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    obtain ⟨hQG, hKF, hKM, hKG⟩ := hIn q hq _ α α₁ hα hα₁ hc hs
    exact gwG_analyticAt hme heM hD hG hq he hm2 U v hQG hKF hKM hKG f
  · intro q hq Φ u hu hΦ hΦ' f
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    obtain ⟨β, β₁, hβ, hβ₁, hc', hs'⟩ := qsmall_le hcw hΦ'
    have hcov := (cube_cov_inputs hme heM hD hG hq (le_refl m') he hML hRM hmM Φ.U u hu
      (hIn q hq _ α α₁ hα hα₁ hc hs).1 (hIn q hq _ β β₁ hβ hβ₁ hc' hs').1).1
    exact gwG_gauge hme heM hD hG q Φ.U u hcov f
  · intro q hq Φ hΦ
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    exact hHB q hq Φ.U α α₁ hα hα₁ hc hs

end WalkFamilies
end CoreLean

end
