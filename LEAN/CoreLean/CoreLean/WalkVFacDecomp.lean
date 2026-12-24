/-
The factor `W_□` of `R_G` (BALABAN_CORE.tex, the proof of `thm:walks` for `G`, the definitions before
`eq:first-remainder` and the step "the identity"), on the fine model: with `P_s = A_s - Δ_𝖺 = D(I - π_D + P_D)D^*`
(`As_sub_Delta`, `R_D = π_D - P_D`), for a form `v` with values in `𝔤` (`π_𝔤v = v`, as `v = G_□h_□J`) the terms with
`I - π` vanish: `D(I - π)D^*(hv) = 0` since `D^*` commutes with `π_𝔤` (`Ds1L_comm_pi`), and `h D(I - π_D)D^*v = 0` since
the bonds of the support of `h_□` lie in `Ω_D^□` (`hW_bond_cubeD`). Hence
`W_□v = K(h_□)v + D(P - P_□)D^*(h_□v) + (DP_□D^*(h_□v) - h_□DP_□D^*v)` (`Wfac_vec`).

* `As_sub_Delta`, `Ds1L_scale_pi`, `D_one_sub_pi_univ`, `hD_one_sub_pi_D`; `PPop`, `PsDT`, `PTop`; `Wfac_vec`;
* `PsD_univ`, `PPop_apply`, `PTop_apply` (the components with the spacing `1`, the factor `a₀^{-2}`).
-/
module

public import CoreLean.WalkVecFirstRem
public import CoreLean.SFVecBridge

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBounds WalkBridge SequenceOperators CompressedInverse

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`A_s - Δ_{𝖺,D} = D(I - π_D + P_D)D^*`.** -/
lemma As_sub_Delta (T : SeqDom) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 T))
    (ΩD : Set (Site (SequenceAverages.N0 T))) :
    Asop T hG U - DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne') =
      D0L ((SequenceAverages.a0 T : ℝ) : ℂ) U ∘ₗ
        (1 - piF0 hG ΩD + PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 ΩD) ∘ₗ
        Ds1L ((SequenceAverages.a0 T : ℝ) : ℂ) U := by
  refine LinearMap.ext fun f => ?_
  simp only [Asop, DeltaAD, RsD, Rop, PsD, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    Module.End.one_apply, map_sub, map_add]
  abel

/-- `π_𝔤` commutes with `D^*` of any spacing, for links in `G^c`. -/
lemma Ds1L_scale_pi (T : SeqDom) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 T))
    (hU : ∀ μ x, U μ x ∈ G.complexified) (a : ℂ) (A : Fin 4 → Site (SequenceAverages.N0 T) → Mat) :
    piF0 hG Set.univ (Ds1L a U A) = Ds1L a U (piF1 hG Set.univ A) := by
  rw [Ds1L_apply, Ds1L_apply, SFBounds.Ds1_scale, SFBounds.Ds1_scale (a := a), map_smul]
  congr 1
  exact SFBounds.Ds1L_comm_pi T hG U hU A

/-- **`D(I - π)D^*w = 0`** for a form `w` with values in `𝔤`. -/
lemma D_one_sub_pi_univ (T : SeqDom) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 T)) (hU : ∀ μ x, U μ x ∈ G.complexified) (a : ℂ)
    {w : Fin 4 → Site (SequenceAverages.N0 T) → Mat} (hw : piF1 hG Set.univ w = w) :
    (1 - piF0 hG Set.univ) (Ds1L a U w) = 0 := by
  rw [LinearMap.sub_apply, Module.End.one_apply, Ds1L_scale_pi T hG U hU a w, hw, sub_self]

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- The local sequence of the cube (a notation, so that its terms stay syntactic). -/
local notation "TT" => cubeT hM hR hq hme heM

include hq in
/-- **`h_□D(I - π_D)D^*v = 0`** for a form `v` with values in `𝔤`. -/
lemma hD_one_sub_pi_D [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x, U μ x ∈ G.complexified) (a : ℂ) {v : Fin 4 → Site (SequenceAverages.N0 S) → Mat}
    (hv : piF1 hG Set.univ v = v) :
    HL (hW S hM hR q) (D0L a U ((1 - piF0 hG (cubeD (S := S) hM hR hq hme heM)) (Ds1L a U v))) = 0 := by
  funext κ x
  show ((hW S hM hR q x : ℝ) : ℂ) • D0L a U ((1 - piF0 hG (cubeD (S := S) hM hR hq hme heM)) (Ds1L a U v)) κ x = 0
  by_cases h0 : hW S hM hR q x = 0
  · simp [h0]
  obtain ⟨hx, hx1⟩ := hW_bond_cubeD hM hR hq hme heM h0 κ
  have hz := D_one_sub_pi_univ S hG U hU a hv
  have hval : ∀ z ∈ cubeD (S := S) hM hR hq hme heM,
      ((1 - piF0 hG (cubeD (S := S) hM hR hq hme heM)) (Ds1L a U v)) z = 0 := fun z hz' => by
    have h1 := congrFun hz z
    simp only [LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply, Pi.zero_apply] at h1 ⊢
    show Ds1L a U v z - (cubeD (S := S) hM hR hq hme heM).indicator (fun x => piProj hG (Ds1L a U v x)) z = 0
    rw [Set.indicator_of_mem hz']
    have : (Set.univ : Set (Site (SequenceAverages.N0 S))).indicator (fun x => piProj hG (Ds1L a U v x)) z =
        piProj hG (Ds1L a U v z) := Set.indicator_of_mem (Set.mem_univ z) _
    change Ds1L a U v z - (Set.univ : Set (Site (SequenceAverages.N0 S))).indicator
      (fun x => piProj hG (Ds1L a U v x)) z = 0 at h1
    rw [this] at h1
    exact h1
  show ((hW S hM hR q x : ℝ) : ℂ) • D0 a U ((1 - piF0 hG (cubeD (S := S) hM hR hq hme heM)) (Ds1L a U v)) κ x = 0
  simp only [D0, Dfw, hval x hx, hval _ hx1]
  simp [Ad]

/-- `DPD^*` of the given sequence (`Ω_D = 𝕋`). -/
def PPop [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) :
    Module.End ℂ (Form1 N (SequenceAverages.N0 S)) :=
  D0L ((SequenceAverages.a0 S : ℝ) : ℂ) U ∘ₗ PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ ∘ₗ
    Ds1L ((SequenceAverages.a0 S : ℝ) : ℂ) U

/-- `P_□` of the local sequence on the `0`-forms of the given sequence. -/
def PsDT [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) :
    Module.End ℂ (Form0 N (SequenceAverages.N0 S)) :=
  PsD TT hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM)

/-- `DP_□D^*` of the local sequence on the forms of the given sequence. -/
def PTop [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) :
    Module.End ℂ (Form1 N (SequenceAverages.N0 S)) :=
  D0L ((SequenceAverages.a0 S : ℝ) : ℂ) U ∘ₗ
    PsD TT hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM) ∘ₗ
    Ds1L ((SequenceAverages.a0 S : ℝ) : ℂ) U

include hq in
/-- **The factor `W_□` on a form with values in `𝔤`**:
`W_□v = K(h_□)v + D(P - P_□)D^*(h_□v) + (DP_□D^*(h_□v) - h_□DP_□D^*v)`. -/
theorem Wfac_vec [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x, U μ x ∈ G.complexified) {v : Fin 4 → Site (SequenceAverages.N0 S) → Mat}
    (hv : piF1 hG Set.univ v = v) :
    WalkIdentities.Wfac (Asop S hG U)
        (Asop S hG U - DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ
          (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'))
        (AsT hM hR hq hme heM hG U - DeltaT hM hR hq hme heM hG U) (HL (hW S hM hR q)) v =
      (HL (hW S hM hR q) (Asop S hG U v) - Asop S hG U (HL (hW S hM hR q) v)) +
        (PPop hG U - PTop hM hR hq hme heM hG U) (HL (hW S hM hR q) v) +
        (PTop hM hR hq hme heM hG U (HL (hW S hM hR q) v) - HL (hW S hM hR q) (PTop hM hR hq hme heM hG U v)) := by
  have hS := As_sub_Delta S hG U Set.univ
  have hT : AsT hM hR hq hme heM hG U - DeltaT hM hR hq hme heM hG U =
      D0L ((SequenceAverages.a0 S : ℝ) : ℂ) U ∘ₗ (1 - piF0 hG (cubeD (S := S) hM hR hq hme heM) +
        PsDT hM hR hq hme heM hG U) ∘ₗ Ds1L ((SequenceAverages.a0 S : ℝ) : ℂ) U :=
    As_sub_Delta (TT) hG U (cubeD (S := S) hM hR hq hme heM)
  have hhv : piF1 hG Set.univ (HL (hW S hM hR q) v) = HL (hW S hM hR q) v := by rw [piF1_hmul, hv]
  have z1 := D_one_sub_pi_univ S hG U hU ((SequenceAverages.a0 S : ℝ) : ℂ) hhv
  have z2 := hD_one_sub_pi_D hM hR hq hme heM hG U hU ((SequenceAverages.a0 S : ℝ) : ℂ) hv
  have z1' : D0L ((SequenceAverages.a0 S : ℝ) : ℂ) U
        ((1 : Module.End ℂ (Form0 N (SequenceAverages.N0 S)))
          (Ds1L ((SequenceAverages.a0 S : ℝ) : ℂ) U (HL (hW S hM hR q) v))) =
      D0L ((SequenceAverages.a0 S : ℝ) : ℂ) U (piF0 hG Set.univ
          (Ds1L ((SequenceAverages.a0 S : ℝ) : ℂ) U (HL (hW S hM hR q) v))) := by
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.sub_apply, z1, map_zero]
  have z2' : HL (hW S hM hR q) (D0L ((SequenceAverages.a0 S : ℝ) : ℂ) U
        ((1 : Module.End ℂ (Form0 N (SequenceAverages.N0 S))) (Ds1L ((SequenceAverages.a0 S : ℝ) : ℂ) U v))) =
      HL (hW S hM hR q) (D0L ((SequenceAverages.a0 S : ℝ) : ℂ) U (piF0 hG (cubeD (S := S) hM hR hq hme heM)
          (Ds1L ((SequenceAverages.a0 S : ℝ) : ℂ) U v))) := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub, ← LinearMap.sub_apply, z2]
  unfold WalkIdentities.Wfac
  rw [hS, hT]
  simp only [PPop, PTop, LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.comp_apply, map_add,
    map_sub]
  rw [z1', z2']
  simp only [PsDT]
  abel

/-- `P_D` on the torus is `P`. -/
lemma PsD_univ [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) :
    PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ =
      Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ := by
  unfold PsD Ps; rw [piB_univ]

/-- **The components of `DPD^*`** with the spacing `1`: `(DPD^*w)_κ(x) = a₀^{-2}(D_κPD^*w)(x)`. -/
lemma PPop_apply [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (w : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (κ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    PPop hG U w κ x = (((SequenceAverages.a0 S : ℝ) : ℂ)⁻¹ ^ 2) •
      Dd true U κ (Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ (Ds1 1 U w)) x := by
  show Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U κ (PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ
    (Ds1 ((SequenceAverages.a0 S : ℝ) : ℂ) U w)) x = _
  rw [PsD_univ, SFBounds.Ds1_scale, map_smul, SFBounds.Dfw_scale, Dd_true, Pi.smul_apply]
  rw [show Dfw 1 U κ (((SequenceAverages.a0 S : ℝ) : ℂ)⁻¹ •
      Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ (Ds1 1 U w)) =
      ((SequenceAverages.a0 S : ℝ) : ℂ)⁻¹ • Dfw 1 U κ (Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
        Set.univ (Ds1 1 U w)) from (DdL true U κ).map_smul _ _]
  rw [Pi.smul_apply, smul_smul, sq]

include hq in
/-- **The components of `DP_□D^*`** with the spacing `1`. -/
lemma PTop_apply [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (w : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (κ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    PTop hM hR hq hme heM hG U w κ x = (((SequenceAverages.a0 S : ℝ) : ℂ)⁻¹ ^ 2) •
      Dd true U κ (PsDT hM hR hq hme heM hG U (Ds1 1 U w)) x := by
  show Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U κ (PsDT hM hR hq hme heM hG U
    (Ds1 ((SequenceAverages.a0 S : ℝ) : ℂ) U w)) x = _
  rw [SFBounds.Ds1_scale, map_smul, SFBounds.Dfw_scale, Dd_true]
  rw [show Dfw 1 U κ (((SequenceAverages.a0 S : ℝ) : ℂ)⁻¹ • PsDT hM hR hq hme heM hG U (Ds1 1 U w)) =
      ((SequenceAverages.a0 S : ℝ) : ℂ)⁻¹ • Dfw 1 U κ (PsDT hM hR hq hme heM hG U (Ds1 1 U w)) from
      (DdL true U κ).map_smul _ _]
  rw [Pi.smul_apply, Pi.smul_apply, smul_smul, sq]

end WalkLocal
end CoreLean

end
