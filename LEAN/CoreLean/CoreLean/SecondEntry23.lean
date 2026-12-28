module

public import CoreLean.SecondEntry10

@[expose] public section

/-! # `lem:second-entry`, SE23: the leaf families

The families from which the others are formed and whose terms do not depend on the second entry (the first paragraph
of the proof of the lemma): the terms of `lem:sup-walks` (`G'_ω`, `Q'G'_ω`, `D G'_ω Q'^*`), of
`lem:transposed-walks` (`a₀²G'_ω` and the operators `W_j(𝐔)`), of `lem:vertex-walks`(i) (`RD^*_𝐔` and
`λ = G_aπRD^*_𝐔`), of `lem:projection-walks` (`P` and `D_𝐔PD^*_𝐔`), of `lem:local-units`(iii) (`𝒰_□`, `𝒱_□`), and the
terms of one cube `Qh²_□`, `Q^*h̄²_□`, `D_𝐔h²_□`, `D^*_𝐔h²_□`. Each reads the quadruple through its configuration only
(`UOnly'`), and so has the property (i) (`SEProper.of_U`). The families of `thm:walks`(i) and `lem:divergence-walks`
are `uonly_gwsK` and `uonly_dwTK`; those of `lem:block-walks`(i) are triple products (`SEProper.triple`).
-/

open Set
open scoped Matrix.Norms.L2Operator Classical

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {e m' : ℕ} (hme : m' + 1 ≤ e)
  (heM : e + 1 ≤ S.mM) {G : GaugeGroup N} (hG : G.LieInput) (RW : ℕ) (hRW : 2 ≤ RW)

/-- `lem:sup-walks`: `a₀²Q'G'_ω`. -/
theorem uonly_supKA : UOnly' (supKA (N := N) hme heM hD) := by uonly2

/-- `lem:sup-walks`, `thm:walks`(iii): `a₀²G'_ω`. -/
theorem uonly_supKG : UOnly' (supKG (N := N) hme heM hD) := by uonly2

/-- `lem:sup-walks`: the terms with the differences. -/
theorem uonly_supKD (κ : Fin 4) (b : Bool) : UOnly' (supKD (N := N) hme heM hD κ b) := by uonly2

/-- `lem:transposed-walks`: `a₀²G'_ω`. -/
theorem uonly_vwTG : UOnly' (vwTG (N := N) hme heM hD) := by uonly2

/-- `D^*_𝐔h²_□`. -/
theorem uonly_vwTD : UOnly' (vwTD (N := N) hD) := by uonly2

/-- **`lem:vertex-walks`(i)**: the family of `RD^*_𝐔`. -/
theorem uonly_vwTRK : UOnly' (vwTRK hG hme heM hD RW hRW) := by uonly2

/-- **`lem:vertex-walks`(i)**: the family of `λ = G_aπRD^*_𝐔`. -/
theorem uonly_vwTLK : UOnly' (vwTLK hG hme heM hD RW hRW) := by
  have hRK := uonly_vwTRK hD hme heM hG RW hRW
  uonly2
  all_goals exact fun ι => hRK _

/-- **`lem:projection-walks`**: the family of `P`. -/
theorem uonly_vwTPK : UOnly' (vwTPK hG hme heM hD RW hRW) := by uonly2

/-- **`lem:projection-walks`**: the family of `D_𝐔PD^*_𝐔`. -/
theorem uonly_pwDKT :
    UOnly' (pwDK hG (ωG := supWalk hD RW) (ωC := sbiWT hD RW hRW) (supKG hme heM hD) (sbiKT hG hme heM hD RW hRW)) := by
  uonly2

/-- **`lem:local-units`(iii)**: the units `𝒰_□`. -/
theorem uonly_unitU :
    UOnly' (fun (q : DCube hD) (Φ : Quad S N) => LinearMap.toContinuousLinearMap (unitU (hD := hD) hme heM hG q.1 Φ.U)) :=
  UOnly'.of_reset fun _ _ => rfl

/-- **`lem:local-units`(iii)**: the units `𝒱_□`. -/
theorem uonly_unitV :
    UOnly' (fun (q : DCube hD) (Φ : Quad S N) => LinearMap.toContinuousLinearMap (unitV (hD := hD) hme heM hG q.1 Φ.U)) :=
  UOnly'.of_reset fun _ _ => rfl

end WalkFamilies
end CoreLean
