module

public import CoreLean.TW17
public import CoreLean.SupW20
public import CoreLean.SFGaugeTransfer

@[expose] public section

/-! # `lem:transposed-walks`(iii): the Laplacian next to the cutoff

BALABAN_CORE.tex, proof of `lem:transposed-walks`(iii) (l. 10146–10166), (W2) of the operator
`(0, f, 0) ↦ (0, G'^T_ωΔ_𝐔f, 0)`. The walk term reads `Δ_𝐔f` only through `h_□Δ_𝐔f` (`walkT_congr_input`), and
`(Δ_𝐔f)(x) = Σ_μ D^*_μD_μf(x)` reads `f` at `x, x ± e_μ` and `𝐔` on the bonds `(μ, x)`, `(μ, x - e_μ)`: so `h_□Δ_𝐔f`
reads `f` on `□̃⁴` and `𝐔` on `□̃⁵` (`cutoff_lap_congr`, `cutoff_lap_local`); `Δ_𝐔` is holomorphic along the moves
(`lap_move_analyticAt`, from `Dfw_analyticAt_of_links`, `Dbw_analyticAt_of_links`), and covariant
(`Lap_gauge'`).
* `cutoff_lap_local`, `cutoff_lap_congr`, `lap_move_analyticAt`, `lapM_gauge`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse Transports SFAnalytic
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`h_□Δ_𝐔g` reads `𝐔` on the bonds of `□̃⁵`.** -/
lemma cutoff_lap_local {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (hM₃ : 3 ≤ S.mM)
    (q : Cube S hM hR) (U U' : Config N (SequenceAverages.N0 S)) (g : Fine → Mat)
    (hUV : ∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → U μ x = U' μ x) :
    hCDir (N := N) S hM hR hD q (Lap 1 U g) = hCDir (N := N) S hM hR hD q (Lap 1 U' g) := by
  funext x
  change (hWDir S hM hR hD q x : ℂ) • Lap 1 U g x = (hWDir S hM hR hD q x : ℂ) • Lap 1 U' g x
  by_cases h0 : hWDir S hM hR hD q x = 0
  · rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
  · have hlap : Lap 1 U g x = Lap 1 U' g x := by
      refine lap_congr_at 1 U U' g x fun μ => ⟨?_, ?_⟩
      · exact hUV μ x (cutoff_bonds_tcube hM hR hD hM₃ q h0 (p := x) (by rw [dinf_self'' S]; omega))
          (cutoff_bonds_tcube hM hR hD hM₃ q h0 (dinf_add_unit x μ))
      · exact hUV μ (x - unit _ μ) (cutoff_bonds_tcube hM hR hD hM₃ q h0 (dinf_sub_unit x μ))
          (by rw [sub_add_cancel]; exact cutoff_bonds_tcube hM hR hD hM₃ q h0 (p := x) (by rw [dinf_self'' S]; omega))
    rw [hlap]

/-- **`h_□Δ_𝐔g` reads `g` at the sites next to the support of `h_□`.** -/
lemma cutoff_lap_congr {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (q : Cube S hM hR)
    (U : Config N (SequenceAverages.N0 S)) {g g' : Fine → Mat}
    (h : ∀ x, hWDir S hM hR hD q x ≠ 0 → ∀ p, Blocks.dinf p x ≤ 1 → g p = g' p) :
    hCDir (N := N) S hM hR hD q (Lap 1 U g) = hCDir (N := N) S hM hR hD q (Lap 1 U g') := by
  funext x
  change (hWDir S hM hR hD q x : ℂ) • Lap 1 U g x = (hWDir S hM hR hD q x : ℂ) • Lap 1 U g' x
  by_cases h0 : hWDir S hM hR hD q x = 0
  · rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
  · have hz : Lap 1 U (g - g') x = 0 := by
      refine lap_zero_at 1 U (g - g') x ?_ fun μ => ⟨?_, ?_⟩
      · rw [Pi.sub_apply, h x h0 x (by rw [dinf_self'' S]; omega), sub_self]
      · rw [Pi.sub_apply, h x h0 _ (dinf_add_unit x μ), sub_self]
      · rw [Pi.sub_apply, h x h0 _ (dinf_sub_unit x μ), sub_self]
    have hlin : Lap 1 U (g - g') x = Lap 1 U g x - Lap 1 U g' x :=
      congrFun (map_sub (LapM U) g g') x
    rw [hlin] at hz
    rw [sub_eq_zero.1 hz]

/-- **`Δ_𝐔` is holomorphic along the moves `w ↦ Quad.move U (v + φw)`.** -/
lemma lap_move_analyticAt (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))) :
    AnalyticAt ℂ (fun w => eclm (LapM (Quad.move U (v + φ w)).U)) 0 := by
  refine eclm_analyticAt fun g => ?_
  refine analyticAt_pi_iff.2 fun x => ?_
  change AnalyticAt ℂ (fun w => ∑ μ, Dbw 1 (Quad.move U (v + φ w)).U μ
    (Dfw 1 (Quad.move U (v + φ w)).U μ g) x) 0
  have hs := Finset.analyticAt_sum (𝕜 := ℂ) (c := (0 : W)) (Finset.univ : Finset (Fin 4))
    (f := fun μ (w : W) => Dbw 1 (Quad.move U (v + φ w)).U μ (Dfw 1 (Quad.move U (v + φ w)).U μ g) x)
    (fun μ _ => ?_)
  · convert hs using 1
    funext w
    simp only [Finset.sum_apply]
  exact Dbw_analyticAt_of_links (1 : ℂ) (U := fun w => (Quad.move U (v + φ w)).U)
    (f := fun w => Dfw 1 (Quad.move U (v + φ w)).U μ g) (move_link_analyticAt U v φ)
    (fun y => Dfw_analyticAt_of_links (1 : ℂ) (U := fun w => (Quad.move U (v + φ w)).U) (f := fun _ => g)
      (move_link_analyticAt U v φ) (fun _ => analyticAt_const) μ y) μ x

/-- **Covariance of `Δ_𝐔`.** -/
lemma lapM_gauge (U : Config N (SequenceAverages.N0 S)) (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) (g : Fine → Mat) :
    LapM (U.gauge u) (fun x => Ad (u x) (g x)) = fun x => Ad (u x) (LapM U g x) :=
  Lap_gauge' 1 U u g

end CoreLean.WalkFamilies
