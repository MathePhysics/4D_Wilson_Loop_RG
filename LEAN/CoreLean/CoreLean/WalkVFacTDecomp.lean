/-
The transposed factor on a form with values in `𝔤` (BALABAN_CORE.tex, the proof of `thm:walks`, the step "the transposed
factor": `V_□^Tu = h_□G_□(-K(h_□)u + h_□DPD^*u - DP_□D^*h_□u)`), on the fine model: with `A_s - Δ_𝖺 = D(I - π + P)D^*` and
`A_{s,□} - Δ_{𝖺,□} = D(I - π_D + P_□)D^*` (`As_sub_Delta`), the parts with `I - π` drop out: `D(I - π)D^*u = 0` for `u` with
values in `𝔤` (`D_one_sub_pi_univ`), and `G_□D(I - π_D)D^*(h_□u) = 0`, since `D^*(h_□u)` has values in `𝔤`, so that
`(I - π_D)D^*(h_□u)` vanishes on `Ω_D` and `D` of it vanishes on the bonds of `Ω_D`, which are all that `G_□` reads
(`piD_D0L_one_sub`, `cinv_P`).

* `piD_D0L_one_sub`; `WfacT_vec`.
-/
module

public import CoreLean.WalkVFacT
public import CoreLean.WalkVFacDecomp

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBounds WalkBridge SequenceOperators CompressedInverse

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`π_DD(I - π_D)D^*w = 0`** for a form `w` with values in `𝔤`. -/
lemma piD_D0L_one_sub (T : SeqDom) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 T)) (hU : ∀ μ x, U μ x ∈ G.complexified) (a : ℂ)
    (ΩD : Set (Site (SequenceAverages.N0 T))) {w : Fin 4 → Site (SequenceAverages.N0 T) → Mat}
    (hw : piF1 hG Set.univ w = w) :
    piF1 hG ΩD (D0L a U ((1 - piF0 hG ΩD) (Ds1L a U w))) = 0 := by
  have hz := D_one_sub_pi_univ T hG U hU a hw
  have hval : ∀ z ∈ ΩD, ((1 - piF0 hG ΩD) (Ds1L a U w)) z = 0 := fun z hz' => by
    have h1 := congrFun hz z
    simp only [LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply, Pi.zero_apply] at h1 ⊢
    show Ds1L a U w z - ΩD.indicator (fun x => piProj hG (Ds1L a U w x)) z = 0
    rw [Set.indicator_of_mem hz']
    have : (Set.univ : Set (Site (SequenceAverages.N0 T))).indicator (fun x => piProj hG (Ds1L a U w x)) z =
        piProj hG (Ds1L a U w z) := Set.indicator_of_mem (Set.mem_univ z) _
    change Ds1L a U w z - (Set.univ : Set (Site (SequenceAverages.N0 T))).indicator
      (fun x => piProj hG (Ds1L a U w x)) z = 0 at h1
    rw [this] at h1
    exact h1
  funext μ x
  show (bondsOf ΩD μ).indicator (fun x => piProj hG (D0L a U ((1 - piF0 hG ΩD) (Ds1L a U w)) μ x)) x = 0
  by_cases hx : x ∈ bondsOf ΩD μ
  · rw [Set.indicator_of_mem hx]
    obtain ⟨h1, h2⟩ := hx
    show piProj hG (D0 a U ((1 - piF0 hG ΩD) (Ds1L a U w)) μ x) = 0
    simp only [D0, Dfw, hval x h1, hval _ h2]
    simpa [Ad] using proj_smul hG 0 (0 : Mat)
  · rw [Set.indicator_of_notMem hx]

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- The local sequence of the cube (a notation, so that its terms stay syntactic). -/
local notation "TT" => cubeT hM hR hq hme heM

include hq in
/-- **The transposed factor on a form with values in `𝔤`**:
`V_□^Tu = h_□G_□(-K(h_□)u + h_□DPD^*u - DP_□D^*(h_□u))`. -/
theorem WfacT_vec [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x, U μ x ∈ G.complexified) {u : Fin 4 → Site (SequenceAverages.N0 S) → Mat}
    (hu : piF1 hG Set.univ u = u) :
    (HL (hW S hM hR q) * GsT hM hR hq hme heM hG U *
      (-(HL (hW S hM hR q) * Asop S hG U - Asop S hG U * HL (hW S hM hR q)) +
        HL (hW S hM hR q) * (Asop S hG U - DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ
          (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')) -
        (AsT hM hR hq hme heM hG U - DeltaT hM hR hq hme heM hG U) * HL (hW S hM hR q)) :
        Module.End ℂ (Form1 N (SequenceAverages.N0 S))) u =
      HL (hW S hM hR q) (GsT hM hR hq hme heM hG U
        (-(HL (hW S hM hR q) (Asop S hG U u) - Asop S hG U (HL (hW S hM hR q) u)) +
          HL (hW S hM hR q) (PPop hG U u) - PTop hM hR hq hme heM hG U (HL (hW S hM hR q) u))) := by
  set D := cubeD (S := S) hM hR hq hme heM
  set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  have hhu : piF1 hG Set.univ (HL (hW S hM hR q) u) = HL (hW S hM hR q) u := by rw [piF1_hmul, hu]
  have eP : (Asop S hG U - DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')) u = PPop hG U u := by
    rw [As_sub_Delta S hG U Set.univ, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.add_apply, map_add,
      D_one_sub_pi_univ S hG U hU a hu, map_zero, zero_add]
    rfl
  have eT : (AsT hM hR hq hme heM hG U - DeltaT hM hR hq hme heM hG U) (HL (hW S hM hR q) u) =
      PTop hM hR hq hme heM hG U (HL (hW S hM hR q) u) +
        D0L a U ((1 - piF0 hG D) (Ds1L a U (HL (hW S hM hR q) u))) := by
    have hT : AsT hM hR hq hme heM hG U - DeltaT hM hR hq hme heM hG U =
        D0L a U ∘ₗ (1 - piF0 hG D + PsDT hM hR hq hme heM hG U) ∘ₗ Ds1L a U :=
      As_sub_Delta (TT) hG U D
    rw [hT, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.add_apply, map_add, add_comm]
    rfl
  have h2 : ∀ f, GsT hM hR hq hme heM hG U (piF1 hG D f) = GsT hM hR hq hme heM hG U f := fun f =>
    cinv_P (piF1_idem hG D) f
  have e0 : GsT hM hR hq hme heM hG U (D0L a U ((1 - piF0 hG D) (Ds1L a U (HL (hW S hM hR q) u)))) = 0 := by
    rw [← h2, piD_D0L_one_sub S hG U hU a D hhu, map_zero]
  rw [LinearMap.sub_apply] at eP eT
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply]
  rw [eP, eT, sub_add_eq_sub_sub, map_sub (GsT hM hR hq hme heM hG U), e0, sub_zero]

end WalkLocal
end CoreLean

end
