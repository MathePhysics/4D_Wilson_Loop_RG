module

public import CoreLean.LW1a
public import CoreLean.FamE

@[expose] public section

/-! # `lem:unit-second-entry`(i): the families of `G₁ - G`

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, "(i)": by `lem:walk-calculus`(ii) the products of the family of
`G𝒫^T` (`p = 1`), of the family of `Δ^{(2)}` on sources (`p = -2`) and of the family of `𝒫` (`p = 1`) form a family with
the exponent `0`, an expansion of `G𝒫^TΔ^{(2)}𝒫 = GΔ^{(2)}_π`; its union with the family `(ℛ_ι)` of `lem:landau-walks`, an
expansion of `GΔ'_π`, is a family `(ℛ^{(1)}_ι)` of `ℛ^{(1)} = G(Δ'_π + Δ^{(2)}_π)`. For a small constant
`lem:walk-expansion-product`(ii) gives the family of `(I - ℛ^{(1)})^{-1} - I` (`FamX.series`), and its products with the
families of `G` and of `𝔰 ↦ Gf_𝔰` (`p' = 1`) are families of `G₁ - G = ((I - ℛ^{(1)})^{-1} - I)G` and of
`𝔰 ↦ (G₁ - G)f_𝔰`, since `Δ_𝖺 - Δ'_π - Δ^{(2)}_π = Δ_𝖺(I - ℛ^{(1)})` (`cinv_perturb`).
* `g1_eq`, `use_i_famx`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SFBounds
  CompressedInverse PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- **`Δ'_π + Δ^{(2)}_π`**. -/
def dPert (D : Set Fine) (Φ : Quad S N) : Module.End ℂ F1 :=
  deltaPiD hG D Φ + pcalTD hG D Φ ∘ₗ delta2D hG D Φ ∘ₗ pcalD hG D Φ

/-- **`G₁ = (1 - G(Δ'_π + Δ^{(2)}_π))^{-1}G`**: the invertibility and the identity, `G = GsD`, for an operator `R` which
equals `G(Δ'_π + Δ^{(2)}_π)` at the forms on the bonds of `Ω_D`. -/
theorem g1_eq (D : Set Fine) (Φ : Quad S N)
    (hKG : IsUnit (ckern (piF1 hG D) (DeltaAD S hG (fun _ => True) logM Φ.U 1 D (aC_ne S))))
    (R Inv : F1 →L[ℂ] F1)
    (hR : ∀ A, piF1 hG D A = A → R A = GsD S hG (fun _ => True) logM Φ.U 1 D (aC_ne S) (dPert hG D Φ A))
    (h1 : (ContinuousLinearMap.id ℂ F1 - R).comp Inv = ContinuousLinearMap.id ℂ F1)
    (h2 : Inv.comp (ContinuousLinearMap.id ℂ F1 - R) = ContinuousLinearMap.id ℂ F1) :
    IsUnit (ckern (piF1 hG D) (DeltaAD S hG (fun _ => True) logM Φ.U 1 D (aC_ne S) - deltaPiD hG D Φ -
      pcalTD hG D Φ ∘ₗ delta2D hG D Φ ∘ₗ pcalD hG D Φ)) ∧
    g1D hG D Φ = (Inv : F1 →ₗ[ℂ] F1) * GsD S hG (fun _ => True) logM Φ.U 1 D (aC_ne S) := by
  set Δ := DeltaAD S hG (fun _ => True) logM Φ.U 1 D (aC_ne S)
  set P := piF1 hG D
  have e : Δ - deltaPiD hG D Φ - pcalTD hG D Φ ∘ₗ delta2D hG D Φ ∘ₗ pcalD hG D Φ = Δ - dPert hG D Φ := by
    rw [dPert, sub_sub]
  obtain ⟨hU, hg⟩ := cinv_perturb_on (R := (R : F1 →ₗ[ℂ] F1)) (fun A => SequenceOperators.piF1_idem hG D A) hKG
    hR (LinearMap.ext fun A => DFunLike.congr_fun h1 A) (LinearMap.ext fun A => DFunLike.congr_fun h2 A)
  refine ⟨by rw [e]; exact hU, ?_⟩
  rw [g1D]
  change cinv P (Δ - deltaPiD hG D Φ - pcalTD hG D Φ ∘ₗ delta2D hG D Φ ∘ₗ pcalD hG D Φ) = _
  rw [e, hg]
  rfl

/-- **`G = GsD`** on the torus. -/
abbrev gvD (ΩD : Set (Tor (ellT S.L S.mT))) (Φ : Quad S N) : Module.End ℂ F1 :=
  GsD S hG (fun _ => True) logM Φ.U 1 (S.ef ⁻¹' ΩD) (aC_ne S)

end WalkFamilies
end CoreLean

end
