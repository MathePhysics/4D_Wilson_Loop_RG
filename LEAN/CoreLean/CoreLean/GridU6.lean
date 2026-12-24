module

public import CoreLean.WilsonLoop.Core.UnitGaugeFormSymm
public import CoreLean.GridU1

@[expose] public section

/-! # The forms `B̃(y, x)` of the gauge fixing across lattices

The left side `(1/i)log((e^{iB}V)(y, x)V(y, x)^{-1})` of `def:unit-form`(i) of configurations and forms agreeing on
boxes agrees (`transLog_agree`, from `trans_agree`), hence so does its linear part `B̃(y, x)` (`Btil_agree`, by
`fderiv_eq_comp` with the local pull-backs). The transpose `B̃ᵀ(y, x)` for the pairings `Σ ntr` is read off from its
pairing with the forms concentrated on one bond (`pairForm1_deltaB`, `btilT_entry`): its value at a bond is
`B̃(y, x)` of the form concentrated there, so it agrees at corresponding bonds (`btilT_corr`) and vanishes at the
bonds outside the box of `y` (`btilT_far`).
* `pairForm1_deltaB`, `transLog_agree`, `Btil_agree`, `deltaB_agree_ofs`, `WalkFamilies.btilT_entry`,
  `btilT_corr`, `btilT_far`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open LatticePaths RelativeAverage RetainedUnit BlockPaths AverageHolo AxialStraightLattice

variable {N : ℕ}

section Gen

variable {n n' : ℕ} [NeZero n] [NeZero n']

/-- **The pairing with a form concentrated on one bond** reads the value there. -/
lemma pairForm1_deltaB (b : Fin 4 × Site n) (Z : Matrix (Fin N) (Fin N) ℂ) (F : Form1 N n) :
    ConcretePairing.pairForm1 (1 : ℂ) (deltaB b Z) F = ntr (Z * F b.1 b.2) := by
  classical
  rw [ConcretePairing.pairForm1_apply', Finset.sum_eq_single b.1]
  · rw [ConcretePairing.wpair_apply, Finset.sum_eq_single b.2]
    · simp [deltaB_apply]
    · intro z _ hz
      rw [deltaB_apply, if_neg (fun h => hz h.2)]
      simp [ntr]
    · simp
  · intro μ _ hμ
    rw [ConcretePairing.wpair_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [deltaB_apply, if_neg (fun h => hμ h.1)]
    simp [ntr]
  · simp

/-- **The left sides of `def:unit-form`(i) of agreeing configurations and `1`-forms agree.** -/
lemma transLog_agree {V : Config N n} {V' : Config N n'} {y : Site n} {y' : Site n'} {R : ℕ}
    (h : AgreeOn V V' y y' R) {B : Form1 N n} {B' : Form1 N n'}
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ μ, B' μ (ofs y' v) = B μ (ofs y v)) (hh : ℕ)
    (hR : 4 * hh + 1 ≤ R) (x : Pts hh) :
    (1 / Complex.I : ℂ) • LogM ((RelativeAverage.trans (moveC V' B') y' hh x *
      (RelativeAverage.trans V' y' hh x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) =
    (1 / Complex.I : ℂ) • LogM ((RelativeAverage.trans (moveC V B) y hh x *
      (RelativeAverage.trans V y hh x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) := by
  rw [trans_agree (moveC_agree h hB) hh hR x, trans_agree h hh hR x]

/-- **The forms `B̃(y, x)` of agreeing configurations agree on agreeing `1`-forms.** -/
lemma Btil_agree {V : Config N n} {V' : Config N n'} {y : Site n} {y' : Site n'} {R : ℕ}
    (h : AgreeOn V V' y y' R) (hh : ℕ) (hR : 4 * hh + 1 ≤ R) (hRn : 2 * (R : ℤ) < (n : ℤ))
    (hRn' : 2 * (R : ℤ) < (n' : ℤ)) {B : Form1 N n} {B' : Form1 N n'}
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ μ, B' μ (ofs y' v) = B μ (ofs y v)) (x : Pts hh) :
    Btil V' y' hh x B' = Btil V y hh x B := by
  set f := fun B : Form1 N n => (1 / Complex.I : ℂ) • LogM ((RelativeAverage.trans (moveC V B) y hh x *
    (RelativeAverage.trans V y hh x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) with hf
  set g := fun B' : Form1 N n' => (1 / Complex.I : ℂ) • LogM ((RelativeAverage.trans (moveC V' B') y' hh x *
    (RelativeAverage.trans V' y' hh x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) with hg
  have hpull : ∀ B'' : Form1 N n', g B'' = f (locPull y y' R B'') := fun B'' =>
    transLog_agree h (fun v hv ν => (locPull_ofs y y' R hRn B'' v hv ν).symm) hh hR x
  have hpush : ∀ B'' : Form1 N n, f B'' = g (locPull y' y R B'') := fun B'' =>
    (transLog_agree h (fun v hv ν => locPull_ofs y' y R hRn' B'' v hv ν) hh hR x).symm
  have hself : ∀ B'' : Form1 N n, f B'' = f (locPull y y R B'') := fun B'' =>
    (transLog_agree (V' := V) (y' := y) (fun _ _ _ => rfl) (fun v hv ν => locPull_ofs y y R hRn B'' v hv ν) hh hR
      x).symm
  have d1 := fderiv_eq_comp f g (LinearMap.toContinuousLinearMap (locPull y y' R))
    (LinearMap.toContinuousLinearMap (locPull y' y R)) hpull hpush
  have d2 := fderiv_eq_comp f f (LinearMap.toContinuousLinearMap (locPull y y R)) (ContinuousLinearMap.id ℂ _) hself
    fun _ => rfl
  have hpp : locPull y y R (locPull y y' R B') = locPull y y R B := by
    rw [locPull_comp y y y' R hRn]
    exact locPull_congr y y' R hB
  show fderiv ℂ g 0 B' = fderiv ℂ f 0 B
  rw [d1, ContinuousLinearMap.comp_apply, d2]
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
  rw [hpp]

/-- **The forms `B̃(y, x)` along `σ`**, for `σ = 1` or if the transports from `y` do not depend on the first path. -/
lemma Btil_agreeP {σ : Equiv.Perm (Fin 4)} {V : Config N n} {V' : Config N n'} {y : Site n} {y' : Site n'} {R : ℕ}
    (h : AgreeP σ V V' y y' R) (hh : ℕ) (hR : 4 * hh + 1 ≤ R) (hRn : 2 * (R : ℤ) < (n : ℤ))
    (hRn' : 2 * (R : ℤ) < (n' : ℤ)) {B : Form1 N n} {B' : Form1 N n'}
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ μ, B' (σ μ) (ofs y' (v ∘ σ.symm)) = B μ (ofs y v))
    (hg : σ = 1 ∨ GoodAt V y hh) (x : Pts hh) :
    Btil V' y' hh ((RetainedSmallField.SignedPerm.ptsP (dirP σ)) x) B' = Btil V y hh x B := by
  rcases hg with rfl | hg
  · exact Btil_agree h hh hR hRn hRn' hB x
  · have e := (dirP σ).Btil_config_of_goodAt 0 y V hh x hg B
    rw [add_zero] at e
    exact (Btil_agree h.toOn hh hR hRn hRn' (isoForm_agreeP V hB) _).trans e

/-- **The forms concentrated on corresponding bonds agree on the boxes.** -/
lemma deltaB_agree_ofs (y : Site n) (y' : Site n') (μ : Fin 4) (w : Fin 4 → ℤ) (R : ℕ)
    (hw : ∀ i, |w i| ≤ (R : ℤ)) (hRn : 2 * (R : ℤ) < (n : ℤ)) (hRn' : 2 * (R : ℤ) < (n' : ℤ))
    (Z : Matrix (Fin N) (Fin N) ℂ) :
    ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν,
      deltaB (μ, ofs y' w) Z ν (ofs y' v) = deltaB (μ, ofs y w) Z ν (ofs y v) := by
  intro v hv ν
  have hv2 : ∀ i, 2 * |v i| < (n : ℤ) := fun i => by have := hv i; omega
  have hv2' : ∀ i, 2 * |v i| < (n' : ℤ) := fun i => by have := hv i; omega
  have hw2 : ∀ i, 2 * |w i| < (n : ℤ) := fun i => by have := hw i; omega
  have hw2' : ∀ i, 2 * |w i| < (n' : ℤ) := fun i => by have := hw i; omega
  have hiff : ofs y' v = ofs y' w ↔ ofs y v = ofs y w :=
    ⟨fun h => by rw [ofs_inj_small y' hv2' hw2' h], fun h => by rw [ofs_inj_small y hv2 hw2 h]⟩
  have e : (ν = μ ∧ ofs y' v = ofs y' w) ↔ (ν = μ ∧ ofs y v = ofs y w) := and_congr_right fun _ => hiff
  rw [deltaB_apply, deltaB_apply]
  by_cases hc : ν = μ ∧ ofs y v = ofs y w
  · have hc' := e.2 hc
    simp only [hc, hc', and_self, ↓reduceIte]
  · have hc' : ¬ (ν = μ ∧ ofs y' v = ofs y' w) := fun h => hc (e.1 h)
    simp only [hc, hc', ↓reduceIte]

end Gen

end GridMaps

namespace WalkFamilies

open Lattices LatticePaths RetainedUnit BlockPaths

variable {N : ℕ} [NeZero N]

/-- **The value of `B̃ᵀ(y, x)M` at a bond** is read off from `B̃(y, x)` of the forms concentrated there:
`ntr(Z(B̃ᵀM)(b)) = ntr(M B̃(δ_bZ))`. -/
lemma btilT_entry (S : SeqDom) (n : ℕ) (V : Config N (MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k n))
    (y : Site (MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k n)) (x : Pts (SequenceAverages.hS S))
    (M : Matrix (Fin N) (Fin N) ℂ) (b : Fin 4 × Site (MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k n))
    (Z : Matrix (Fin N) (Fin N) ℂ) :
    ntr (Z * btilT S n V y x M b.1 b.2) = ntr (M * Btil V y (SequenceAverages.hS S) x (deltaB b Z)) := by
  rw [← GridMaps.pairForm1_deltaB, ConcretePairing.pairForm1_symm]
  show pF S n (btilT S n V y x M) (deltaB b Z) = _
  rw [btilT, ConcretePairing.transpose_spec, ntrP_apply]
  rfl

end WalkFamilies
end CoreLean
