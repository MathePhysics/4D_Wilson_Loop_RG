module

public import CoreLean.GridMW1
public import CoreLean.SecondEntry12
public import CoreLean.SecondEntry13

@[expose] public section

/-! # `lem:second-entry`, SE14: the families of `lem:minimiser-walks`

The properties (i) and (ii) for the families of `G_π - G` and `W_π` (`lem:landau-walks`), of `Qh²·(G_π - G)·Q^*h̄²`
(`cor:landau-block-inverse`), of `(Y + 𝒵)^{-1}` (`lem:block-inverse-walks`, reading the configuration only), of
`(QG_πQ^* + 𝒵)^{-1}` (`lem:perturbed-block-inverse`), and of the terms `𝒯_κ` of `(QG_πQ^* + 𝒵)^{-1}·Qh²·W_π`
(`lem:minimiser-walks`(iii)), which act on sources in divergence form through their `1`-forms on the last cube.
-/

open Set
open scoped Matrix.Norms.L2Operator Classical

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet SFBounds
  GridMaps

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
  {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (GG : GaugeGroup N) (hG : GG.LieInput)
  {RW : ℕ} (hRW : 2 ≤ RW) {RX : ℕ} (hRXW : RX ≤ RW) (γb : ℝ)
  (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N))

/-- `Qh²_□` and `Q^*h̄²_□` read the configuration only. -/
lemma uonly_mwKQ : UOnly' (mwKQ (N := N) hD) := UOnly'.of_reset fun _ _ => rfl

lemma uonly_mwKQs : UOnly' (mwKQs (N := N) hD) := UOnly'.of_reset fun _ _ => rfl

/-- **`Y = Qh²·G·Q^*h̄²`**, with `G` at the reset quadruple, reads the configuration only. -/
lemma uonly_mwKYB : UOnly' (mwKYB hme heM hD GG hG RW hRW) := by
  uonly2

/-- **`(Y + 𝒵)^{-1}`** reads the configuration only. -/
lemma uonly_mwKY : UOnly' (mwKY hme heM hD GG hG RW hRW hRXW γb) :=
  uonly_biPK hG hRXW γb (uonly_mwKYB hD hme heM GG hG hRW)

/-- **`G_π - G`**: the products `ℛ_{ι₁}⋯ℛ_{ιₙ}G_κ`. -/
theorem seProper_mwKPd :
    SEProper 𝔔 (VOk GG) (mwωPd hD RW hRW) (mwKPd hme heM hD GG hG RW hRW) :=
  SEProper.lwKP (seProper_lwR hme heM hG 𝔔 hRW) (SEProper.of_U _ _ (uonly_gwsK hme heM hD GG hG RW hRW))

/-- **`Qh²·(G_π - G)·Q^*h̄²`.** -/
theorem seProper_mwKZ :
    SEProper 𝔔 (VOk GG) (mwωZ hD RW hRW) (mwKZ hme heM hD GG hG RW hRW) :=
  SEProper.trip3 (SEProper.of_U _ _ (uonly_mwKQ hD)) (seProper_mwKPd hD hme heM GG hG hRW 𝔔)
    (SEProper.of_U _ _ (uonly_mwKQs hD))

/-- **`(QG_πQ^* + 𝒵)^{-1}`.** -/
theorem seProper_mwKM :
    SEProper 𝔔 (VOk GG) (mwωM hD RW hRW hRXW) (mwKM hme heM hD GG hG RW hRW hRXW γb) :=
  SEProper.pbK (SEProper.of_U _ _ (uonly_mwKY hD hme heM GG hG hRW hRXW γb)) (seProper_mwKZ hD hme heM GG hG hRW 𝔔)

/-- **`W_π`**: `W` and the products `ℛ_{ι₁}⋯ℛ_{ιₙ}W_κ`. -/
theorem seProper_mwKW :
    SEProper 𝔔 (VOk GG) (mwωW hD RW hRW) (mwKW hme heM hD GG hG RW hRW) :=
  SEProper.lwKU (seProper_lwR hme heM hG 𝔔 hRW) (SEProper.of_U _ _ (uonly_dwTK hme heM hD GG hG RW hRW))

/-- **`W_π` reads the source through its `1`-form.** -/
theorem seReads_mwKW : SEReads (mwωW hD RW hRW) (mwKW hme heM hD GG hG RW hRW) :=
  SEReads.lwKU _ _ (seReads_dwTK hme heM hG hRW)

/-- **The terms `𝒯_κ` of `lem:minimiser-walks`(iii)** have the property (i). -/
theorem seProper_mwKT :
    SEProper 𝔔 (VOk GG) (trip3W (mwωM hD RW hRW hRXW) (walkZ hD RW) (mwωW hD RW hRW))
      (mwKT hme heM hD GG hG RW hRW hRXW γb) :=
  SEProper.trip3 (seProper_mwKM hD hme heM GG hG hRW hRXW γb 𝔔) (SEProper.of_U _ _ (uonly_mwKQ hD))
    (seProper_mwKW hD hme heM GG hG hRW 𝔔)

/-- **The terms `𝒯_κ` read the source through its `1`-form** on the last cube of their walks. -/
theorem seReads_mwKT :
    SEReads (trip3W (mwωM hD RW hRW hRXW) (walkZ hD RW) (mwωW hD RW hRW)) (mwKT hme heM hD GG hG RW hRW hRXW γb) :=
  SEReads.trip3 _ _ (seReads_mwKW hD hme heM GG hG hRW)

end WalkFamilies
end CoreLean
