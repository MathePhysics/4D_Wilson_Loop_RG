module

public import CoreLean.RemChartW
public import CoreLean.GridU1

@[expose] public section

/-! # The linearising step `D̃` of the unit form at corresponding bonds of two lattices

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps. The step `D̃(B)(c)` (`Dt`) is the solution `z`
with `‖z‖ ≤ a` of `z = C̃(B − δ_c(Lq_c)^{-1}z)(c)` where it is unique (`retainedDivergenceSelectedFixed`); it depends on
the map `z ↦ C̃(B − ι_c z)(c)` only (`selectedFixed_congr`). For configurations agreeing on the box of the radius
`R ≥ 7h + 2` around `y` and `y'`, the forms `ι_c z` (`iotaC`, concentrated on the central bond with the value
`(Lq_c)^{-1}z`) agree on the box (`iotaC_agree`: `q_c` agrees by `qc_agree`, the central bonds by `deltaB_agree`), so
for forms agreeing on the box the maps agree (`Ct_agree`) and so do the steps (`Dt_agree`).
* `selectedFixed_congr`, `iotaC_agree`, `Dt_agree`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices LatticePaths RelativeAverage RetainedUnit MultiscaleAverages SequenceAverages

/-- **The selected fixed point depends on the map of the fixed point at the parameter only.** -/
lemma selectedFixed_congr {E E' X : Type*} [NormedAddCommGroup X] (Φ : E × X → X) (Φ' : E' × X → X) (a : ℝ)
    (p : E) (p' : E') (h : ∀ x, Φ' (p', x) = Φ (p, x)) :
    WalkLocal.retainedDivergenceSelectedFixed Φ' a p' = WalkLocal.retainedDivergenceSelectedFixed Φ a p := by
  unfold WalkLocal.retainedDivergenceSelectedFixed
  have hf : (fun x => Φ' (p', x)) = (fun x => Φ (p, x)) := funext h
  show (fun g : X → X => if hh : ∃! x, ‖x‖ ≤ a ∧ g x = x then Classical.choose hh.exists else 0)
      (fun x => Φ' (p', x)) =
    (fun g : X → X => if hh : ∃! x, ‖x‖ ≤ a ∧ g x = x then Classical.choose hh.exists else 0) (fun x => Φ (p, x))
  rw [hf]

variable {N : ℕ} {n n' : ℕ} [NeZero n] [NeZero n']

/-- **The forms `ι_c z` agree on the box.** -/
lemma iotaC_agreeP [NeZero N] {σ : Equiv.Perm (Fin 4)} {V : Config N n} {V' : Config N n'} {y : Site n} {y' : Site n'} {R : ℕ}
    (hV : AgreeP σ V V' y y' R) (hh : ℕ) (hR : 7 * hh + 2 ≤ R) (hRn : 2 * (R : ℤ) < (n : ℤ))
    (hRn' : 2 * (R : ℤ) < (n' : ℤ)) (μ : Fin 4) (Z : Matrix (Fin N) (Fin N) ℂ) :
    ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν,
      iotaC V' y' (σ μ) hh Z (σ ν) (ofs y' (v ∘ σ.symm)) = iotaC V y μ hh Z ν (ofs y v) := by
  intro v hv ν
  have hq := qc_agreeP hV hh hR hRn hRn' μ
  show deltaB (bZero y' (σ μ) hh) (Ring.inverse (((2 * hh + 1 : ℕ) : ℂ) • qc V' y' (σ μ) hh) Z) (σ ν) (ofs y' (v ∘ σ.symm)) =
    deltaB (bZero y μ hh) (Ring.inverse (((2 * hh + 1 : ℕ) : ℂ) • qc V y μ hh) Z) ν (ofs y v)
  rw [hq]
  exact deltaB_agreeP σ y y' μ hh R (by omega) hRn hRn' _ v hv ν

/-- **The steps `D̃` agree** for configurations and forms agreeing on the box of the radius `R ≥ 7h + 2`. -/
lemma Dt_agreeP [NeZero N] {σ : Equiv.Perm (Fin 4)} {V : Config N n} {V' : Config N n'} {y : Site n} {y' : Site n'} {R : ℕ}
    (hV : AgreeP σ V V' y y' R) (hh : ℕ) (hR : 7 * hh + 2 ≤ R) (hRn : 2 * (R : ℤ) < (n : ℤ))
    (hRn' : 2 * (R : ℤ) < (n' : ℤ)) (μ : Fin 4) (a : ℝ) {B : Form1 N n} {B' : Form1 N n'}
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν, B' (σ ν) (ofs y' (v ∘ σ.symm)) = B ν (ofs y v)) :
    Dt V' y' (σ μ) hh a B' = Dt V y μ hh a B := by
  unfold Dt
  refine selectedFixed_congr _ _ a B B' fun Z => ?_
  show Ct V' (B' - iotaC V' y' (σ μ) hh Z) y' (σ μ) hh = Ct V (B - iotaC V y μ hh Z) y μ hh
  refine Ct_agreeP hV hh hR hRn hRn' (fun v hv ν => ?_) μ
  show B' (σ ν) (ofs y' (v ∘ σ.symm)) - iotaC V' y' (σ μ) hh Z (σ ν) (ofs y' (v ∘ σ.symm)) = B ν (ofs y v) - iotaC V y μ hh Z ν (ofs y v)
  rw [hB v hv ν, iotaC_agreeP hV hh hR hRn hRn' μ Z v hv ν]

end GridMaps
end CoreLean
