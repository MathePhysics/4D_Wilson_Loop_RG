module

public import CoreLean.MW2e7
public import CoreLean.MW2e8
public import CoreLean.MW4c1a
public import CoreLean.US11b

@[expose] public section

/-! # `lem:unit-second-entry`, US11c: the outputs of `(𝒯^{(1)}_κ)` at the second entry

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, "The term of the current": "The computation of the proof of Lemma
`minimiser-walks`(iv), with `𝒯^{(1)}_κ` in the place of `𝒯_κ`". A family `(𝒯_κ)` from sources in divergence form to
data with the exponent `0`, whose walks end with a cube of the radius `0`, on a family of local domains with
`𝔔(□, 0) ⊆ 𝔔_X(□, 0)`, has at an admissible quadruple the output
`‖𝒯_κ𝔰(c)‖ ≤ b_κc_{se}γΣ_{y₃}e^{-δd_ω(c_-, y₃)}a_{y₃}^{-3}` at the second entry, read on its region (`data_term_le` with
the bound of the second entry at the last cube, `second_entry_last2`, with the frames at the cubes of `𝒟`).
* `family_hwb`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds Transports SmallFieldBlocks
  AxialStraightLattice

open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

/-- **The outputs of a family into data at the second entry**, with the bound of the second entry at the last cubes. -/
theorem family_hwb {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}
    (hRM : S.L ≤ S.R * S.L ^ S.mM) (hLT : 10 < S.L ^ S.mT) (hM3 : 3 ≤ S.mM)
    {G : GaugeGroup N} {ccube cE γ β : ℝ} {RX : ℕ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hγ : 0 ≤ γ)
    (hFrame : FrameProviderD G hD ccube)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    (h𝔔 : ∀ q, 𝔔 q 0 ⊆ QXT (hM := hM) (hR := hR) G ccube cE RX γ β q 0)
    {J : Type} {ωT : J → RWalk hD RW} {bT : J → ℝ}
    {KT : J → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) →L[ℂ] (SequenceIndex.LBond S → Matrix (Fin N) (Fin N) ℂ)} {B δ : ℝ}
    (hfT : IsWalkFamily G (divKind β) (dataKind S) 𝔔 B 0 δ ωT bT KT) (hlast : ∀ t, (ωT t).last.2 = 0)
    (t : J) (Φ : Quad S N) (hadm : Admissible hD RW 𝔔 (ωT t).X Φ) (c : SequenceIndex.LBond S)
    (hc : cm c ∈ enl (ωT t).first.1 ((ωT t).first.2 + 4)) :
    ‖KT t Φ (secondRest (enl (ωT t).last.1 ((ωT t).last.2 + 4)) Φ) c‖ ≤ bT t * (cse S * γ) *
      ∑ y3 ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl (ωT t).last.1 ((ωT t).last.2 + 4)),
        Real.exp (-(δ * (ωT t).dist (cm c) y3.1)) * vectorBlockSpacing S y3.1 ^ (-3 : ℤ) := by
  have hread : KT t Φ (secondRest (enl (ωT t).last.1 ((ωT t).last.2 + 4)) Φ) = KT t Φ (Φ.K, Φ.ψ, Φ.p) := by
    rw [secondRest_eq_rest β]
    exact (hfT.reads_last t Φ hadm (Φ.K, Φ.ψ, Φ.p)).symm
  rw [hread]
  have hΦm : Φ ∈ 𝔔 (ωT t).last.1 0 := by
    have := (ωT t).adm_cube hadm (ωT t).last_mem
    rwa [hlast t] at this
  have hqm : (toDomainsDirichlet S hM hR hD).InD (ωT t).last.1 := ((ωT t).mem _ (ωT t).last_mem).1
  obtain ⟨hsm, hvx⟩ := qxt_last (h𝔔 _ hΦm)
  have hsec : ∀ y3 : Bp S, y3.1 ∈ enl (ωT t).last.1 ((ωT t).last.2 + 4) →
      (divKind (N := N) (S := S) β).blk Φ.U (Φ.K, Φ.ψ, Φ.p) y3 ≤
        cse S * γ * vectorBlockSpacing S y3.1 ^ (-3 : ℤ) := fun y3 hy3 =>
    second_entry_last2 hD hLT hM3 hβ0 hβ1 hγ hFrame hqm hsm hvx y3 (by rw [hlast t] at hy3; exact hy3)
  have h := data_term_le hRM (ωT t) (hfT.b_nonneg t) (Φ := Φ) (KT t Φ)
    (fun y hy => hfT.bound t Φ hadm (Φ.K, Φ.ψ, Φ.p) y hy) hsec c hc
  refine h.trans (le_of_eq ?_)
  ring

end WalkFamilies
end CoreLean

end
