module

public import CoreLean.DW3
public import CoreLean.SecondEntry10

@[expose] public section

/-! # `lem:second-entry`, SE11: the families of `G` and of the divergence walks read the configuration only

`thm:walks`, `lem:g-walks`, `lem:projection-walks`, `lem:local-units` and `lem:divergence-walks`: their terms do not
depend on the second entry. The family of `G` is formed from `G₀` and the chains of `πR_Gπ`, whose terms are those of
(G1), (G2) and of the four directions (`UOnly'.godK`, generic in the families of the directions); the directions are
the products (G4)–(G11) of `lem:g-walks` (`uonly_gwsKd`); then `uonly_gwsK`, and the family of `lem:divergence-walks`
(`uonly_dwTK`).
-/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SmallFieldDecay CompressedInverse WalkIdentities
open scoped Classical

variable {N : ℕ} [NeZero N]
variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The family of `G`** reads the configuration only when the families of the directions do. -/
theorem UOnly'.godK {RW : ℕ} {I0 : Type} {Id : Fin 4 → Type}
    {ω0 : I0 → RWalk hD RW} {ωd : ∀ κ, Id κ → RWalk hD RW}
    {ωK ωC : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW}
    {K0 : I0 → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
    {Kd : ∀ κ, Id κ → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)}
    (h0 : UOnly' K0) (hd : ∀ κ, UOnly' (Kd κ)) :
    UOnly' (godK hme heM hD hG (ω0 := ω0) (ωd := ωd) (ωK := ωK) (ωC := ωC) K0 Kd) := by
  have d0 := hd 0
  have d1 := hd 1
  have d2 := hd 2
  have d3 := hd 3
  uonly2

variable (G) in
/-- **The families of the four directions** of `lem:g-walks` read the configuration only. -/
theorem uonly_gwsKd (RW : ℕ) (hRW : 2 ≤ RW) (κ : Fin 4) : UOnly' (gwsKd hme heM hD G hG RW hRW κ) := by
  uonly2

variable (G) in
/-- **The family of `G`** (`thm:walks`(i)) reads the configuration only. -/
theorem uonly_gwsK (RW : ℕ) (hRW : 2 ≤ RW) : UOnly' (gwsK hme heM hD G hG RW hRW) :=
  UOnly'.godK hme heM hD hG (by uonly2) (uonly_gwsKd hme heM hD G hG RW hRW)

/-- **The family of `D_𝐔PD^*_𝐔`** reads the configuration only when those of `G'` and of `C` do. -/
theorem UOnly'.pwDK {RW : ℕ} {IG IC : Type} {ωG : IG → RWalk hD RW} {ωC : IC → RWalk hD RW}
    {KG : IG → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)}
    {KC : IC → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)}
    (hKG : UOnly' KG) (hKC : UOnly' KC) : UOnly' (pwDK hG (ωG := ωG) (ωC := ωC) KG KC) := by
  uonly2

/-- **The family of `lem:divergence-walks`** reads the configuration only when its inputs do. -/
theorem UOnly'.dwK {RW : ℕ} {IG IP IU IV : Type} {ωG : IG → RWalk hD RW} {ωP : IP → RWalk hD RW}
    {ωU : IU → RWalk hD RW} {ωV : IV → RWalk hD RW}
    {KG : IG → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
    {KP : IP → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
    {KU : IU → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
    {KV : IV → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
    (hKG : UOnly' KG) (hKP : UOnly' KP) (hKU : UOnly' KU) (hKV : UOnly' KV) :
    UOnly' (dwK (ωG := ωG) (ωP := ωP) (ωU := ωU) (ωV := ωV) KG KP KU KV) := by
  uonly2

variable (G) in
/-- **The family of `lem:divergence-walks`** (`Ω_D = 𝕋`) reads the configuration only. -/
theorem uonly_dwTK (RW : ℕ) (hRW : 2 ≤ RW) : UOnly' (dwTK hme heM hD G hG RW hRW) :=
  UOnly'.dwK hD (uonly_gwsK hme heM hD G hG RW hRW) (UOnly'.pwDK hD hG (by uonly2) (by uonly2)) (by uonly2)
    (by uonly2)

end WalkFamilies
end CoreLean
