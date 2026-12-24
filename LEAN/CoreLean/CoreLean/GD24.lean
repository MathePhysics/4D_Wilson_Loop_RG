module

public import CoreLean.GD23

@[expose] public section

/-! # `lem:g-walks`: the family of `G` from the families of the directions, of (G1), (G2), and of `G_0`

BALABAN_CORE.tex, proof of `lem:g-walks` (l. 9958–9988): the chain of the three steps — the union of the four directions
with (G1), (G2) (`gw_RG_family`), the compression by `π` (`gw_R_family`), and the series (`gw_G_family`) — for one
sequence, with the remainder constant `θ = N(B_K + B_C + |a₀^{-1}|Σ_κB_κ)` and the condition `c₁(½, δ/2)N''θ ≤ ½`.
* `godW`, `godK`, `gw_G_of_dir`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SmallFieldDecay CompressedInverse WalkIdentities
open scoped Classical

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
variable {G : GaugeGroup N} (hG : G.LieInput)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "cl" => LinearMap.toContinuousLinearMap
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
set_option quotPrecheck false in
local notation "QD" => {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}
local notation "a0c" => (((SequenceAverages.a0 S : ℝ) : ℂ))

/-- **The walks of the family of `G`** from those of `G₀` and of the four directions (`gw_G_of_dir`). -/
abbrev godW {RW : ℕ} {I0 : Type} {Id : Fin 4 → Type} (ω0 : I0 → RWalk hD RW) (ωd : ∀ κ, Id κ → RWalk hD RW)
    (ωK ωC : QD → RWalk hD RW) :=
  gwGW ω0 (rgW (hD' := hD) (RW := RW) ωd ωK ωC)

/-- **The terms of the family of `G`** from those of `G₀` and of the four directions (`gw_G_of_dir`). -/
abbrev godK {RW : ℕ} {I0 : Type} {Id : Fin 4 → Type} {ω0 : I0 → RWalk hD RW} {ωd : ∀ κ, Id κ → RWalk hD RW}
    {ωK ωC : QD → RWalk hD RW} (K0 : I0 → Quad S N → Forms →L[ℂ] Forms)
    (Kd : ∀ κ, Id κ → Quad S N → Forms →L[ℂ] (Fine → Mat)) :=
  gwGK (ω0 := ω0) (ωR := rgW (hD' := hD) (RW := RW) ωd ωK ωC) K0
    (fun ι Φ => (piL1 hG S).comp ((rgK (G := G) (hme := hme) (heM := heM) (hD' := hD) (hG := hG) Kd ι Φ).comp
      (piL1 hG S)))

/-- **The family of `G`** from the families of the directions (exponent `0`), of (G1), (G2), and of `G_0`. -/
theorem gw_G_of_dir {RW : ℕ} (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {cw : ℝ}
    {P : Quad S N → Prop} (β : ℝ) {δ B0 : ℝ} (hδ : 0 < δ) (Bd : Fin 4 → ℝ)
    {Id : Fin 4 → Type} {ωd : ∀ κ, Id κ → RWalk hD RW} {Kd : ∀ κ, Id κ → Quad S N → Forms →L[ℂ] (Fine → Mat)}
    (hdir : ∀ κ : Fin 4, HasFamE G sourceKind1 sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw) (Bd κ) 0 δ P (ωd κ)
      (Kd κ) (fun Φ => ∑ q : QD,
      (cl (DdL true Φ.U κ * gwTerms hG hM hR hme heM hD Φ.U q.2)).comp (cl (gwG hG hM hR hme heM hD Φ.U q.1))))
    {ωK : QD → RWalk hD RW} {bK : QD → ℝ} {BK : ℝ}
    (hKf : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind1 (Qw (hM := hM) (hR := hR) (N := N) G cw) BK 0 δ
      ωK bK (fun q Φ => oneCubeG hD (fun q _ U => gwK hG hM hR hme heM hD U q) q.1 Φ))
    {ωC : QD → RWalk hD RW} {bC : QD → ℝ} {BC : ℝ}
    (hCf : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind1 (Qw (hM := hM) (hR := hR) (N := N) G cw) BC 0 δ
      ωC bC (fun q Φ => oneCubeG hD (fun q _ U => gwC hG hM hR hme heM hD U q) q.1 Φ))
    (hPg : ∀ Φ, P Φ → GwGood hme heM hD hG Φ.U)
    (hr1 : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 2) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsmall : (S.toContSeq).c1 (1 / 2) (δ / 2) * countN2 S.L RW *
      (Real.sqrt N * (Real.sqrt N * (BK + BC + (‖a0c⁻¹‖ * Bd 0 + ‖a0c⁻¹‖ * Bd 1 + ‖a0c⁻¹‖ * Bd 2 +
        ‖a0c⁻¹‖ * Bd 3)))) ≤ 1 / 2)
    (hP : ∀ Φ, P Φ → Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ)
    (hM2 : 2 ≤ S.mM) (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hRMT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hK : ∀ Φ, P Φ → ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piF1 hG (scalarCubeDir hM hR hme heM hD q)) (vectorCubeOp hM hR hme heM hD hG Φ.U q)))
    {I0 : Type} {ω0 : I0 → RWalk hD RW} {b0 : I0 → ℝ} {K0 : I0 → Quad S N → Forms →L[ℂ] Forms}
    (h0 : IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) (Qw (hM := hM) (hR := hR) (N := N) G cw)
      B0 1 δ ω0 b0 K0)
    (hx0 : ∀ Φ, P Φ → IsWalkExpansion K0 Φ (cl (WalkIdentities.G0 (fun q => HL (hWDir S hM hR hD q))
      (vectorCubeGreen hM hR hme heM hD hG Φ.U))))
    (h0r : ∀ ι, (ω0 ι).first.2 = 0) (h0L : LieValued G K0)
    (h0V : ∀ ι Φ f μ x, x ∉ enl (ω0 ι).first.1 0 → K0 ι Φ f μ x = 0) :
    ∃ b : I0 ⊕ ProdIdx ω0 (gwChainW (rgW (hD' := hD) (RW := RW) ωd ωK ωC)) → ℝ,
      (∀ ι, (godW hD ω0 ωd ωK ωC ι).first.2 = 0) ∧
      LieValued G (godK hme heM hD hG (ω0 := ω0) (ωd := ωd) (ωK := ωK) (ωC := ωC) K0 Kd) ∧
      (∀ i Φ f μ x, x ∉ enl (godW hD ω0 ωd ωK ωC i).first.1 0 →
        godK hme heM hD hG (ω0 := ω0) (ωd := ωd) (ωK := ωK) (ωC := ωC) K0 Kd i Φ f μ x = 0) ∧
      IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) (Qw (hM := hM) (hR := hR) (N := N) G cw)
        (B0 + (S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ (0 : ℤ).natAbs * countN2 S.L RW * B0 *
          (2 * (Real.sqrt N * (Real.sqrt N * (BK + BC + (‖a0c⁻¹‖ * Bd 0 + ‖a0c⁻¹‖ * Bd 1 + ‖a0c⁻¹‖ * Bd 2 +
            ‖a0c⁻¹‖ * Bd 3)))))) 1 (δ / 2 / 2) (godW hD ω0 ωd ωK ωC) b
        (godK hme heM hD hG (ω0 := ω0) (ωd := ωd) (ωK := ωK) (ωC := ωC) K0 Kd) ∧
      ∀ Φ, P Φ → IsWalkExpansion (godK hme heM hD hG (ω0 := ω0) (ωd := ωd) (ωK := ωK) (ωC := ωC) K0 Kd) Φ (cl (GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'))) := by
  have hRG := gw_RG_family RW G hme heM hD hG cw Bd hdir hKf hCf
  have hR := gw_R_family hme heM hD hG hRG hPg
  exact gw_G_family hme heM hD hG h28 hsep β hδ hr1 hr2 hsmall hP hM2 hRMS hn hRMT hK hR h0 hx0 h0r h0L h0V

end WalkFamilies
end CoreLean

end
