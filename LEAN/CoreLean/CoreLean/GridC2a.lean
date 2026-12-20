import CoreLean.GridMW1

/-! # The forms `B^{(l)}` and their second derivatives across lattices

`Bseq_agree`: the dimensionless forms `B^{(l)}` of configurations and `1`-forms which agree on the fine boxes of the
radii `radL_l` agree on the boxes of the levels, by induction on the levels with `relLog_agree` (as `Qcomp_agree`, with
the relative averages in place of their linear parts). The second derivatives at `0` of two functions which are each
other's composites with continuous linear maps `ρ`, `σ` correspond, `D²g(0)(a, b) = D²f(0)(ρa, ρb)`, without any
differentiability, when `σρ` and `ρσ` are idempotent (`fderiv2_of_comp_idem`): a function `g = g ∘ σρ` with `σρ`
linear and idempotent is a translate of itself near `σρx`, so it is differentiable at `x` exactly when it is at `σρx`.
The local pull-backs compose (`locPull_comp`), so `σρ` and `ρσ` are idempotent for the pull-backs between two boxes.
* `Bseq_agree`, `Bseq_agree₂`, `locPull_comp`, `fderiv_of_comp_idem`, `fderiv_eq_comp_outer`, `fderiv2_of_comp_idem`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open LatticePaths

variable {N : ℕ}

section Derivs

variable {E F G H K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K]
  [NormedSpace ℂ K]

/-- **The derivative of a composite with a linear map whose round trip is idempotent.** If `g = f ∘ ρ`, `f = g ∘ σ`,
and `σρ` is idempotent, then `Dg(x) = Df(ρx) ∘ ρ` at every `x`: by the chain rule where `f` is differentiable at `ρx`;
otherwise `g` is not differentiable at `x`, since `g` is its own translate by `x - σρx` and `f = g ∘ σ`. -/
lemma fderiv_of_comp_idem (f : E → G) (g : F → G) (ρ : F →L[ℂ] E) (σ : E →L[ℂ] F) (hg : ∀ x, g x = f (ρ x))
    (hf : ∀ y, f y = g (σ y)) (hQ : ∀ x, σ (ρ (σ (ρ x))) = σ (ρ x)) (x : F) :
    fderiv ℂ g x = (fderiv ℂ f (ρ x)).comp ρ := by
  have eg : g = f ∘ ρ := funext hg
  by_cases hd : DifferentiableAt ℂ f (ρ x)
  · rw [eg, fderiv_comp x hd ρ.differentiableAt, ρ.fderiv]
  · have hnd : ¬ DifferentiableAt ℂ g x := by
      intro hgd
      apply hd
      -- `g` is its own translate by `d = x - σρx`
      have e : ∀ z, g z = g (z + (x - σ (ρ x))) := fun z => by
        rw [hg z, hf (ρ z), hg (z + (x - σ (ρ x))), hf (ρ (z + (x - σ (ρ x)))), map_add, map_add, map_sub,
          map_sub, hQ x, sub_self, add_zero]
      have h1 : DifferentiableAt ℂ (fun z => g (z + (x - σ (ρ x)))) (σ (ρ x)) := by
        have h2 : σ (ρ x) + (x - σ (ρ x)) = x := by abel
        exact DifferentiableAt.comp (σ (ρ x)) (h2.symm ▸ hgd) (differentiableAt_id.add_const _)
      have h3 : DifferentiableAt ℂ g (σ (ρ x)) := h1.congr_of_eventuallyEq (Filter.Eventually.of_forall e)
      rw [show f = g ∘ σ from funext hf]
      exact h3.comp (ρ x) σ.differentiableAt
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd,
      ContinuousLinearMap.zero_comp]

/-- **The derivative at `0` of a function of a local part, with linear maps outside.** When `g = Φ ∘ f ∘ ρ` and
`f = Ψ ∘ g ∘ σ`, then `Dg(0) = Φ ∘ Df(0) ∘ ρ`: by the chain rule if `f` is differentiable at `0`, and otherwise
neither is and both derivatives vanish. -/
lemma fderiv_eq_comp_outer (f : E → H) (g : F → K) (Φ : H →L[ℂ] K) (Ψ : K →L[ℂ] H) (ρ : F →L[ℂ] E) (σ : E →L[ℂ] F)
    (hg : ∀ x, g x = Φ (f (ρ x))) (hf : ∀ y, f y = Ψ (g (σ y))) :
    fderiv ℂ g 0 = Φ.comp ((fderiv ℂ f 0).comp ρ) := by
  have eg : g = Φ ∘ (f ∘ ρ) := funext hg
  have ef : f = Ψ ∘ (g ∘ σ) := funext hf
  by_cases hd : DifferentiableAt ℂ f 0
  · have hd' : DifferentiableAt ℂ f (ρ 0) := by rw [map_zero]; exact hd
    rw [eg, fderiv_comp (0 : F) Φ.differentiableAt (hd'.comp (0 : F) ρ.differentiableAt), Φ.fderiv,
      fderiv_comp (0 : F) hd' ρ.differentiableAt, ρ.fderiv, map_zero]
  · have hd' : ¬ DifferentiableAt ℂ g 0 := fun hd' => hd (by
      rw [ef]
      exact Ψ.differentiableAt.comp 0
        ((by rw [map_zero]; exact hd' : DifferentiableAt ℂ g (σ 0)).comp 0 σ.differentiableAt))
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd',
      ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

/-- **The second derivatives at `0` of two composites correspond**: if `g = f ∘ ρ`, `f = g ∘ σ`, and `σρ`, `ρσ` are
idempotent, then `D²g(0)(a, b) = D²f(0)(ρa, ρb)`. -/
lemma fderiv2_of_comp_idem (f : E → G) (g : F → G) (ρ : F →L[ℂ] E) (σ : E →L[ℂ] F) (hg : ∀ x, g x = f (ρ x))
    (hf : ∀ y, f y = g (σ y)) (hQ : ∀ x, σ (ρ (σ (ρ x))) = σ (ρ x)) (hP : ∀ y, ρ (σ (ρ (σ y))) = ρ (σ y))
    (a b : F) : fderiv ℂ (fderiv ℂ g) 0 a b = fderiv ℂ (fderiv ℂ f) 0 (ρ a) (ρ b) := by
  have h1 : ∀ x, fderiv ℂ g x = (ContinuousLinearMap.compL ℂ F E G).flip ρ (fderiv ℂ f (ρ x)) := fun x => by
    rw [fderiv_of_comp_idem f g ρ σ hg hf hQ x]
    rfl
  have h2 : ∀ y, fderiv ℂ f y = (ContinuousLinearMap.compL ℂ E F G).flip σ (fderiv ℂ g (σ y)) := fun y => by
    rw [fderiv_of_comp_idem g f σ ρ hf hg hP y]
    rfl
  rw [fderiv_eq_comp_outer (fderiv ℂ f) (fderiv ℂ g) _ _ ρ σ h1 h2]
  rfl

end Derivs

section Pull

/-- **Local pull-backs compose**: pulling back from the box around `y` to that around `y'`, then to that around `y''`,
is pulling back from `y` to `y''`. -/
lemma locPull_comp {n n' n'' : ℕ} [NeZero n] [NeZero n'] [NeZero n''] (y'' : Site n'') (y' : Site n') (y : Site n)
    (R : ℕ) (hRn' : 2 * (R : ℤ) < (n' : ℤ)) (x : Fin 4 → Site n → Matrix (Fin N) (Fin N) ℂ) :
    locPull y'' y' R (locPull y' y R x) = locPull y'' y R x := by
  classical
  funext ν z
  show (if ∀ i, |(z i - y'' i).valMinAbs| ≤ (R : ℤ) then
      locPull y' y R x ν (ofs y' fun i => (z i - y'' i).valMinAbs) else 0) =
    (if ∀ i, |(z i - y'' i).valMinAbs| ≤ (R : ℤ) then x ν (ofs y fun i => (z i - y'' i).valMinAbs) else 0)
  split_ifs with hz
  · exact locPull_ofs y' y R hRn' x _ hz ν
  · rfl

end Pull

section Comp

open MultiscaleAverages LevelsBridge RelativeAverage AxialStraightLattice PairConcrete

variable (hh : ℕ) {m k m' k' : ℕ}

/-- **The forms `B^{(l)}` of configurations and `1`-forms agreeing on fine boxes agree on the boxes of the levels**
(the radii of `Mpow_agree`). -/
lemma Bseq_agree (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop) (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)
    (U : Config N (nn hh m k 0)) (U' : Config N (nn hh m' k' 0)) (B : Form1 N (nn hh m k 0))
    (B' : Form1 N (nn hh m' k' 0)) :
    ∀ (l : ℕ), l ≤ k → l ≤ k' → ∀ (y : Site (nn hh m k l)) (y' : Site (nn hh m' k' l)) (R : ℕ),
      AgreeOn U U' (upN hh m k l y) (upN hh m' k' l y') (radL hh l R) →
      (∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL hh l R : ℤ)) → ∀ μ,
        B' μ (ofs (upN hh m' k' l y') v) = B μ (ofs (upN hh m k l y) v)) →
      ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ κ,
        Bseq hh m' k' inN log U' B' l κ (ofs y' v) = Bseq hh m k inN log U B l κ (ofs y v)
  | 0, _, _, y, y', R, _, hA, v, hv, κ => hA v hv κ
  | l + 1, hl, hl', y, y', R, hU, hA, v, hv, κ => by
    set R₂ := (2 * hh + 1) * R + 5 * hh + (2 * hh + 1) + 1 with hR₂
    have hQ := Bseq_agree inN log U U' B B' l (by omega) (by omega) (up hh m k l y) (up hh m' k' l y') R₂ hU hA
    have hM := Mpow_agree hh inN log U U' l (by omega) (by omega) (up hh m k l y) (up hh m' k' l y') R₂ hU
    show relLog (Mpow hh m' k' inN log U' l) (Bseq hh m' k' inN log U' B' l) (up hh m' k' l (ofs y' v)) κ hh =
      relLog (Mpow hh m k inN log U l) (Bseq hh m k inN log U B l) (up hh m k l (ofs y v)) κ hh
    rw [up_ofs hh m' k' l (by omega), up_ofs hh m k l (by omega)]
    have hL : (0 : ℤ) ≤ Lz hh := by unfold Lz; omega
    have hw : ∀ i, |Lz hh * v i| + ((7 * hh + 2 : ℕ) : ℤ) ≤ (R₂ : ℤ) := fun i => by
      have := hv i
      have : Lz hh * |v i| ≤ Lz hh * (R : ℤ) := mul_le_mul_of_nonneg_left this hL
      rw [abs_mul, abs_of_nonneg hL]
      unfold Lz at this ⊢
      rw [hR₂]
      push_cast
      nlinarith
    refine relLog_agree (hM.shift _ _ hw) (fun w hw' μ => ?_) κ hh le_rfl
    rw [ofs_ofs, ofs_ofs]
    refine hQ _ (fun i => ?_) μ
    have h1 := hw i
    have h2 := hw' i
    show |Lz hh * v i + w i| ≤ _
    exact (abs_add_le _ _).trans (by omega)

/-- `Bseq_agree` for two equal values of `h`. -/
lemma Bseq_agree₂ (hh hh' : ℕ) (hhh : hh' = hh) {m k m' k' : ℕ}
    (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop) (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)
    (U : Config N (nn hh m k 0)) (U' : Config N (nn hh' m' k' 0)) (B : Form1 N (nn hh m k 0))
    (B' : Form1 N (nn hh' m' k' 0)) (l : ℕ) (hl : l ≤ k) (hl' : l ≤ k')
    (y : Site (nn hh m k l)) (y' : Site (nn hh' m' k' l)) (R : ℕ)
    (hU : AgreeOn U U' (upN hh m k l y) (upN hh' m' k' l y') (radL hh l R))
    (hA : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL hh l R : ℤ)) → ∀ μ,
      B' μ (ofs (upN hh' m' k' l y') v) = B μ (ofs (upN hh m k l y) v))
    (v : Fin 4 → ℤ) (hv : ∀ i, |v i| ≤ (R : ℤ)) (κ : Fin 4) :
    Bseq hh' m' k' inN log U' B' l κ (ofs y' v) = Bseq hh m k inN log U B l κ (ofs y v) := by
  subst hh'
  exact Bseq_agree hh inN log U U' B B' l hl hl' y y' R hU hA v hv κ

end Comp

end GridMaps
end CoreLean
