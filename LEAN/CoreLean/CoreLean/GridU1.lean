import CoreLean.GridSOW

/-! # The unit averages across lattices

The left side `unitLog` of `eq:unit-average` of configurations and `1`-forms agreeing on boxes agrees (from
`avgM_agree` and `moveC_agree`), hence so does its linear part `Q̃ = Q^{pl}` (`Qpl_agree`, by `fderiv_eq_comp` with
the local pull-backs, as `Qlin_agree`), and so do the maps `q_c = Q̃ ∘ δ_{b₀(c)}` (`qc_agree`) and the remainders
`C̃` (`Ct_agree`): the objects of `def:unit-average` at a site are determined by the configuration on a box around it.
* `ofs_inj_small`, `deltaB_agree`, `unitLog_agree`, `Qpl_agree`, `qc_agree`, `Ct_agree`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open LatticePaths RelativeAverage RetainedUnit

variable {N : ℕ}

section Unit

variable {n n' : ℕ} [NeZero n] [NeZero n']

/-- Two small offsets of a site are equal only if the offsets are. -/
lemma ofs_inj_small (y : Site n) {v w : Fin 4 → ℤ} (hv : ∀ i, 2 * |v i| < (n : ℤ)) (hw : ∀ i, 2 * |w i| < (n : ℤ))
    (h : ofs y v = ofs y w) : v = w := by
  funext i
  rw [← vma_ofs_sub y v hv i, ← vma_ofs_sub y w hw i, h]

/-- **The forms concentrated on the central bonds of two agreeing sites agree on the boxes.** -/
lemma deltaB_agree (y : Site n) (y' : Site n') (μ : Fin 4) (hh R : ℕ) (hR : hh ≤ R)
    (hRn : 2 * (R : ℤ) < (n : ℤ)) (hRn' : 2 * (R : ℤ) < (n' : ℤ)) (Z : Matrix (Fin N) (Fin N) ℂ) :
    ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν,
      deltaB (bZero y' μ hh) Z ν (ofs y' v) = deltaB (bZero y μ hh) Z ν (ofs y v) := by
  intro v hv ν
  have hs : ∀ i, |(Pi.single μ (hh : ℤ) : Fin 4 → ℤ) i| ≤ (R : ℤ) := fun i => by
    by_cases hi : i = μ
    · subst hi; rw [Pi.single_eq_same, abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast hR
    · rw [Pi.single_eq_of_ne hi, abs_zero]; positivity
  have hv2 : ∀ i, 2 * |v i| < (n : ℤ) := fun i => by have := hv i; omega
  have hv2' : ∀ i, 2 * |v i| < (n' : ℤ) := fun i => by have := hv i; omega
  have hs2 : ∀ i, 2 * |(Pi.single μ (hh : ℤ) : Fin 4 → ℤ) i| < (n : ℤ) := fun i => by have := hs i; omega
  have hs2' : ∀ i, 2 * |(Pi.single μ (hh : ℤ) : Fin 4 → ℤ) i| < (n' : ℤ) := fun i => by have := hs i; omega
  have hiff : ofs y' v = ofs y' (Pi.single μ (hh : ℤ)) ↔ ofs y v = ofs y (Pi.single μ (hh : ℤ)) :=
    ⟨fun h => by rw [ofs_inj_small y' hv2' hs2' h], fun h => by rw [ofs_inj_small y hv2 hs2 h]⟩
  have e : (ν = μ ∧ ofs y' v = ofs y' (Pi.single μ (hh : ℤ))) ↔ (ν = μ ∧ ofs y v = ofs y (Pi.single μ (hh : ℤ))) :=
    and_congr_right fun _ => hiff
  rw [deltaB_apply, deltaB_apply]
  simp only [bZero]
  by_cases hc : ν = μ ∧ ofs y v = ofs y (Pi.single μ (hh : ℤ))
  · have hc' := e.2 hc
    simp only [hc, hc', and_self, ↓reduceIte]
  · have hc' : ¬ (ν = μ ∧ ofs y' v = ofs y' (Pi.single μ (hh : ℤ))) := fun h => hc (e.1 h)
    simp only [hc, hc', ↓reduceIte]

/-- **The left sides of `eq:unit-average` of agreeing configurations and `1`-forms agree.** -/
lemma unitLog_agree {V : Config N n} {V' : Config N n'} {y : Site n} {y' : Site n'} {R : ℕ}
    (h : AgreeOn V V' y y' R) {B : Form1 N n} {B' : Form1 N n'}
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ μ, B' μ (ofs y' v) = B μ (ofs y v)) (μ : Fin 4) (hh : ℕ)
    (hR : 7 * hh + 2 ≤ R) : unitLog V' B' y' μ hh = unitLog V B y μ hh := by
  unfold unitLog
  rw [avgM_agree (moveC_agree h hB) μ hh hR, avgM_agree h μ hh hR]

/-- **The linear parts `Q̃ = Q^{pl}(V)` of agreeing configurations agree on agreeing `1`-forms.** -/
lemma Qpl_agree {V : Config N n} {V' : Config N n'} {y : Site n} {y' : Site n'} {R : ℕ}
    (h : AgreeOn V V' y y' R) (hh : ℕ) (hR : 7 * hh + 2 ≤ R) (hRn : 2 * (R : ℤ) < (n : ℤ))
    (hRn' : 2 * (R : ℤ) < (n' : ℤ)) {B : Fin 4 → Site n → Matrix (Fin N) (Fin N) ℂ}
    {B' : Fin 4 → Site n' → Matrix (Fin N) (Fin N) ℂ}
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ μ, B' μ (ofs y' v) = B μ (ofs y v)) (μ : Fin 4) :
    Qpl V' y' μ hh B' = Qpl V y μ hh B := by
  have hpull : ∀ B'' : Fin 4 → Site n' → Matrix (Fin N) (Fin N) ℂ,
      unitLog V' B'' y' μ hh = unitLog V (locPull y y' R B'') y μ hh := fun B'' =>
    unitLog_agree h (fun v hv ν => (locPull_ofs y y' R hRn B'' v hv ν).symm) μ hh hR
  have hpush : ∀ B'' : Fin 4 → Site n → Matrix (Fin N) (Fin N) ℂ,
      unitLog V B'' y μ hh = unitLog V' (locPull y' y R B'') y' μ hh := fun B'' =>
    (unitLog_agree h (fun v hv ν => locPull_ofs y' y R hRn' B'' v hv ν) μ hh hR).symm
  have hself : ∀ B'' : Fin 4 → Site n → Matrix (Fin N) (Fin N) ℂ,
      unitLog V B'' y μ hh = unitLog V (locPull y y R B'') y μ hh := fun B'' =>
    (unitLog_agree (V' := V) (y' := y) (fun _ _ _ => rfl) (fun v hv ν => locPull_ofs y y R hRn B'' v hv ν) μ hh
      hR).symm
  have d1 := fderiv_eq_comp (fun B => unitLog V B y μ hh) (fun B' => unitLog V' B' y' μ hh)
    (LinearMap.toContinuousLinearMap (locPull y y' R)) (LinearMap.toContinuousLinearMap (locPull y' y R)) hpull hpush
  have d2 := fderiv_eq_comp (fun B => unitLog V B y μ hh) (fun B => unitLog V B y μ hh)
    (LinearMap.toContinuousLinearMap (locPull y y R)) (ContinuousLinearMap.id ℂ _) hself fun _ => rfl
  have hpp : locPull y y R (locPull y y' R B') = locPull y y R B := by
    rw [locPull_comp y y y' R hRn]
    exact locPull_congr y y' R hB
  have key : fderiv ℂ (fun B' => unitLog V' B' y' μ hh) 0 B' = fderiv ℂ (fun B => unitLog V B y μ hh) 0 B := by
    rw [d1, ContinuousLinearMap.comp_apply, d2]
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
    rw [hpp]
  show (((2 * hh + 1 : ℕ) : ℂ))⁻¹ • fderiv ℂ (fun B' => unitLog V' B' y' μ hh) 0 B' =
    (((2 * hh + 1 : ℕ) : ℂ))⁻¹ • fderiv ℂ (fun B => unitLog V B y μ hh) 0 B
  rw [key]

/-- **The maps `q_c` of agreeing configurations agree.** -/
lemma qc_agree {V : Config N n} {V' : Config N n'} {y : Site n} {y' : Site n'} {R : ℕ}
    (h : AgreeOn V V' y y' R) (hh : ℕ) (hR : 7 * hh + 2 ≤ R) (hRn : 2 * (R : ℤ) < (n : ℤ))
    (hRn' : 2 * (R : ℤ) < (n' : ℤ)) (μ : Fin 4) : qc V' y' μ hh = qc V y μ hh := by
  ext1 Z
  show Qpl V' y' μ hh (deltaB (bZero y' μ hh) Z) = Qpl V y μ hh (deltaB (bZero y μ hh) Z)
  exact Qpl_agree h hh hR hRn hRn' (deltaB_agree y y' μ hh R (by omega) hRn hRn' Z) μ

/-- **The remainders `C̃` of agreeing configurations and `1`-forms agree.** -/
lemma Ct_agree {V : Config N n} {V' : Config N n'} {y : Site n} {y' : Site n'} {R : ℕ}
    (h : AgreeOn V V' y y' R) (hh : ℕ) (hR : 7 * hh + 2 ≤ R) (hRn : 2 * (R : ℤ) < (n : ℤ))
    (hRn' : 2 * (R : ℤ) < (n' : ℤ)) {B : Form1 N n} {B' : Form1 N n'}
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ μ, B' μ (ofs y' v) = B μ (ofs y v)) (μ : Fin 4) :
    Ct V' B' y' μ hh = Ct V B y μ hh := by
  unfold Ct
  rw [unitLog_agree h hB μ hh hR, Qpl_agree h hh hR hRn hRn' hB μ]

end Unit

end GridMaps
end CoreLean
