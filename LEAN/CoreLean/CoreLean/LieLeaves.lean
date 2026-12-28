module

public import CoreLean.WalkEnds0
public import CoreLean.FF6
public import CoreLean.GWG1
public import CoreLean.BlockInverseIV

@[expose] public section

/-!
# The values in `𝔤^c` of the first factors of the walk terms

F593: the first factors of the terms of the families of `prop:parameter-field` are the terms `h_□G_□h_□` of
`lem:g-walks` (and the units `h_□G_□h_□f_𝔰`); `G_□ = vectorCubeGreen` is a compressed inverse, whose values are fixed
by `π` (`P_cinv`), hence lie in `𝔤^c`, and `h_□` is a real scalar.
* `piF1_val_mem`, `vectorCubeGreen_val_mem`, `HL_val_mem`, `gwF_val_mem`, `oneCubeG_gwF_lieValued`, `HL_apply_zero`,
  `oneCubeG_gwF_vanish`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators CompressedInverse

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

omit [NeZero N] in
/-- The values of `π` lie in `𝔤^c`. -/
lemma piF1_val_mem {n : ℕ} (D : Set (Site n)) (A : Form1 N n) (μ : Fin 4) (x : Site n) :
    piF1 hG D A μ x ∈ G.lieC := by
  show (bondsOf D μ).indicator (fun x => piProj hG (A μ x)) x ∈ G.lieC
  by_cases hx : x ∈ bondsOf D μ
  · rw [Set.indicator_of_mem hx]; exact proj_mem hG _
  · rw [Set.indicator_of_notMem hx]; exact (G.lieCSubmodule hG).zero_mem

omit [NeZero N] in
include hG in
/-- The values of a real multiple of a `𝔤^c`-valued form lie in `𝔤^c`. -/
lemma HL_val_mem {n : ℕ} (h : Site n → ℝ) (J : Form1 N n) (hJ : ∀ μ x, J μ x ∈ G.lieC) (μ : Fin 4) (x : Site n) :
    HL h J μ x ∈ G.lieC := by
  rw [HL_apply]
  exact (G.lieCSubmodule hG).smul_mem _ (hJ μ x)

omit [NeZero N] in
/-- A real multiple vanishes where the multiplier does. -/
lemma HL_apply_zero {n : ℕ} (h : Site n → ℝ) (J : Form1 N n) (μ : Fin 4) {x : Site n} (hx : h x = 0) :
    HL h J μ x = 0 := by
  rw [HL_apply]
  simp [hmul, hx]

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

/-- The values of `G_□` lie in `𝔤^c`: `G_□` is the compressed inverse with the projection `π`. -/
lemma vectorCubeGreen_val_mem (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (A : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    vectorCubeGreen hM hR hme heM hD hG U q A μ x ∈ G.lieC := by
  have h := P_cinv (piF1_idem hG (scalarCubeDir hM hR hme heM hD q))
    (T := vectorCubeOp hM hR hme heM hD hG U q) A
  have e : vectorCubeGreen hM hR hme heM hD hG U q A =
      piF1 hG (scalarCubeDir hM hR hme heM hD q) (vectorCubeGreen hM hR hme heM hD hG U q A) := h.symm
  rw [e]
  exact piF1_val_mem hG _ _ μ x

/-- The values of `h_□G_□h_□` lie in `𝔤^c`. -/
lemma gwF_val_mem (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR) (A : Form1 N (SequenceAverages.N0 S))
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    gwF hM hR hme heM hD hG U q A μ x ∈ G.lieC := by
  simp only [gwF, mul_apply_eq_comp]
  exact HL_val_mem hG _ _ (vectorCubeGreen_val_mem hG hme heM hD U q _) μ x

/-- **The terms of one cube `h_□G_□h_□` are `𝔤^c`-valued.** -/
lemma oneCubeG_gwF_lieValued {ΩD : Set (Tor (ellT S.L S.mT))} (hD' : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] :
    LieValued G (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD').InD q}) Φ =>
      oneCubeG hD' (fun q _ U => gwF hM hR hme heM hD' hG U q) q.1 Φ) := by
  intro q Φ f μ x
  simp only [oneCubeG, q.2, ↓reduceDIte, LinearMap.coe_toContinuousLinearMap']
  exact gwF_val_mem hG hme heM hD' Φ.U q.1 f μ x

/-- **The terms of one cube vanish off `□̃⁰`** (`h_□` does). -/
lemma oneCubeG_gwF_vanish {ΩD : Set (Tor (ellT S.L S.mT))} (hD' : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
    (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD').InD q}) (Φ : Quad S N)
    (f : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∉ enl q.1 0) :
    oneCubeG hD' (fun q _ U => gwF hM hR hme heM hD' hG U q) q.1 Φ f μ x = 0 := by
  simp only [oneCubeG, q.2, ↓reduceDIte, LinearMap.coe_toContinuousLinearMap', gwF, mul_apply_eq_comp]
  exact HL_apply_zero _ _ μ (hWDir_zero_of_not_mem0 hD' hx)

end WalkFamilies
end CoreLean

end
