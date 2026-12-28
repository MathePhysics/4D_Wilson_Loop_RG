module

public import CoreLean.GridBox
public import CoreLean.GridQLayer
public import CoreLean.GridHess
public import CoreLean.WilsonLoop.Core.SequenceAveragesCovariance

@[expose] public section

/-! # The forms `B^{(l)}` and their second derivatives across lattices

`Bseq_agree`: the dimensionless forms `B^{(l)}` of configurations and `1`-forms which agree on the fine boxes of the
radii `radL_l` agree on the boxes of the levels, by induction on the levels with `relLog_agree` (as `Qcomp_agree`, with
the relative averages in place of their linear parts). The second derivatives at `0` of two functions which are each
other's composites with continuous linear maps `ρ`, `σ` correspond, `D²g(0)(a, b) = D²f(0)(ρa, ρb)`, without any
differentiability, when `σρ` and `ρσ` are idempotent (`fderiv2_of_comp_idem`): a function `g = g ∘ σρ` with `σρ`
linear and idempotent is a translate of itself near `σρx`, so it is differentiable at `x` exactly when it is at `σρx`.
The local pull-backs compose (`locPull_comp`), so `σρ` and `ρσ` are idempotent for the pull-backs between two boxes.
* `Bseq_agree`, `Bseq_agree₂`, `locPull_comp`, `fderiv_of_comp_idem`, `fderiv_eq_comp_outer`, `fderiv2_of_comp_idem`.

Along a permutation `σ` of the directions the relative averages are carried where the transports of the configuration and of
the moved configuration do not depend on the first path (`relLog_agreeP`), at the levels below `l` for `B^{(l)}`
(`RemBox`, `Bseq_agreeP`). This holds for small `1`-forms where it holds for the configuration (`LevGood`,
`eventually_remBox`), and there `B^{(l)}` is analytic at `0` (`cone_of_levGood`); so the second derivatives at `0` correspond
(`fderiv2_of_eventually_comp`).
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

/-- **The second derivative at `0` of a function which is a composite with a linear map near `0`**, for a function `f` which is
twice continuously differentiable at `0`. -/
lemma fderiv2_of_eventually_comp {f : E → G} {g : F → G} {ρ : F →L[ℂ] E} (hf : ContDiffAt ℂ 2 f 0)
    (hg : g =ᶠ[nhds 0] fun x => f (ρ x)) (a b : F) :
    fderiv ℂ (fderiv ℂ g) 0 a b = fderiv ℂ (fderiv ℂ f) 0 (ρ a) (ρ b) := by
  have hρ : Filter.Tendsto ρ (nhds 0) (nhds 0) := by
    have h := ρ.continuous.tendsto 0
    rwa [map_zero] at h
  have hd : ∀ᶠ y in nhds (0 : E), DifferentiableAt ℂ f y :=
    (hf.eventually (by simp)).mono fun y h => h.differentiableAt (by norm_num)
  have h1 : fderiv ℂ g =ᶠ[nhds 0] fun x => (ContinuousLinearMap.compL ℂ F E G).flip ρ (fderiv ℂ f (ρ x)) := by
    filter_upwards [hg.eventuallyEq_nhds, hρ.eventually hd] with x hx hdx
    have h2 : fderiv ℂ (fun x => f (ρ x)) x = (fderiv ℂ f (ρ x)).comp (fderiv ℂ ρ x) := fderiv_comp x hdx ρ.differentiableAt
    rw [hx.fderiv_eq, h2, ρ.fderiv]
    rfl
  have hd2 : DifferentiableAt ℂ (fderiv ℂ f) (ρ 0) := by
    rw [map_zero]
    exact (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h3 : fderiv ℂ (fun x => (ContinuousLinearMap.compL ℂ F E G).flip ρ (fderiv ℂ f (ρ x))) 0 =
      ((ContinuousLinearMap.compL ℂ F E G).flip ρ).comp ((fderiv ℂ (fderiv ℂ f) (ρ 0)).comp ρ) := by
    have h4 := fderiv_comp (0 : F) ((ContinuousLinearMap.compL ℂ F E G).flip ρ).differentiableAt
      (hd2.comp (0 : F) ρ.differentiableAt)
    rw [ContinuousLinearMap.fderiv, fderiv_comp (0 : F) hd2 ρ.differentiableAt, ρ.fderiv] at h4
    exact h4
  rw [h1.fderiv_eq, h3, map_zero]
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

section CompP

open MultiscaleAverages LevelsBridge RelativeAverage AxialStraightLattice PairConcrete AxialReference
open WilsonLoop (MeanTransportsConeBond)
open AverageHolo (moveC)
open RetainedSmallField (SignedPerm)

local notation "logS" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)
local notation "allN" => fun _ : (Matrix (Fin N) (Fin N) ℂ)ˣ => True

/-- **A `1`-form which agrees with `B` along `σ` agrees with the permuted form.** -/
lemma isoForm_agreeP {σ : Equiv.Perm (Fin 4)} {n n' : ℕ} [NeZero n] (V : Config N n) {y : Site n} {y' : Site n'} {R : ℕ}
    {B : Form1 N n} {B' : Form1 N n'}
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ μ, B' (σ μ) (ofs y' (v ∘ σ.symm)) = B μ (ofs y v)) :
    ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ∀ μ,
      B' μ (ofs y' w) = RetainedUnit.isoForm (dirP σ) 0 V B μ (ofs ((dirP σ).apply y) w) := by
  intro w hw ν
  obtain ⟨μ, rfl⟩ := σ.surjective ν
  have hv : w = (w ∘ σ) ∘ σ.symm := by rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  have e : (dirP σ).inv (ofs ((dirP σ).apply y) w - 0) = ofs y (w ∘ σ) := by
    rw [sub_zero, dirP_inv, dirP_apply]
    funext i
    simp [ofs]
  have e1 : RetainedUnit.isoForm (dirP σ) 0 V B (σ μ) (ofs ((dirP σ).apply y) w) =
      B (σ.symm (σ μ)) ((dirP σ).inv (ofs ((dirP σ).apply y) w - 0)) := rfl
  rw [e1, e, Equiv.symm_apply_apply, ← hB (w ∘ σ) (fun i => hw _) μ, ← hv]

/-- **The relative averages along `σ`**: configurations and `1`-forms which agree along `σ` have the same relative averages at
corresponding bonds, for `σ = 1` or if the transports of the configuration and of the moved configuration from the two ends of
the bond do not depend on the first path. -/
lemma relLog_agreeP {σ : Equiv.Perm (Fin 4)} {n n' : ℕ} [NeZero n] [NeZero n'] {V : Config N n} {V' : Config N n'} {y : Site n}
    {y' : Site n'} {R : ℕ} (h : AgreeP σ V V' y y' R) {B : Form1 N n} {B' : Form1 N n'}
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ μ, B' (σ μ) (ofs y' (v ∘ σ.symm)) = B μ (ofs y v)) (κ : Fin 4) (hh : ℕ)
    (hR : 7 * hh + 2 ≤ R)
    (hg : σ = 1 ∨ (GoodAt V y hh ∧ GoodAt (moveC V B) y hh) ∧
      GoodAt V (cPlus y κ hh) hh ∧ GoodAt (moveC V B) (cPlus y κ hh) hh) :
    relLog V' B' y' (σ κ) hh = relLog V B y κ hh := by
  rcases hg with rfl | ⟨⟨g₀, g₀'⟩, g₁, g₁'⟩
  · exact relLog_agree h hB κ hh hR
  refine (relLog_agree h.toOn (isoForm_agreeP V hB) (σ κ) hh hR).trans ?_
  -- the site factors of the permuted data
  have hs : ∀ z, GoodAt V z hh → GoodAt (moveC V B) z hh →
      siteFactor ((dirP σ).config 0 V) (RetainedUnit.isoForm (dirP σ) 0 V B) ((dirP σ).apply z + 0) hh =
        siteFactor V B z hh := by
    intro z g g'
    unfold siteFactor
    rw [← (dirP σ).moveC_config]
    refine congrArg (fun Z => expU ((((2 * hh + 1 : ℕ) : ℂ) ^ 4)⁻¹ • Z)) ?_
    refine (Fintype.sum_equiv ((dirP σ).ptsEquiv hh) _ _ fun x => ?_).symm
    simp only [SignedPerm.ptsEquiv, Equiv.coe_fn_mk]
    rw [(dirP σ).trans_config_of_goodAt 0 z (moveC V B) hh x g', (dirP σ).trans_config_of_goodAt 0 z V hh x g]
  have hf : (dirP σ).neg κ = false := rfl
  have key : relLog ((dirP σ).config 0 V) (RetainedUnit.isoForm (dirP σ) 0 V B) ((dirP σ).apply y + 0) ((dirP σ).σ κ) hh =
      relLog V B y κ hh := by
    unfold relLog relAvg
    rw [(dirP σ).cPlus_iso 0 y κ hh hf, hs _ g₀ g₀', hs _ g₁ g₁', ← (dirP σ).moveC_config,
      (dirP σ).avgM_config 0 y (moveC V B) κ hh hf, (dirP σ).avgM_config 0 y V κ hh hf]
  rwa [add_zero] at key

variable (hh : ℕ) {m k m' k' : ℕ}

/-- **The transports of the averages of `U` and of the averages moved by `B^{(l)}` do not depend on the first path** at the points
which `B^{(l)}` reads on the box of the radius `R` around `y`. -/
def RemBox (m k : ℕ) (U : Config N (nn hh m k 0)) (B : Form1 N (nn hh m k 0)) : ∀ l, Site (nn hh m k l) → ℕ → Prop
  | 0, _, _ => True
  | l + 1, y, R =>
    (∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (((2 * hh + 1) * R + (2 * hh + 1) : ℕ) : ℤ)) →
      GoodAt (Mpow hh m k allN logS U l) (ofs (up hh m k l y) w) hh ∧
        GoodAt (moveC (Mpow hh m k allN logS U l) (Bseq hh m k allN logS U B l)) (ofs (up hh m k l y) w) hh) ∧
      RemBox m k U B l (up hh m k l y) ((2 * hh + 1) * R + 5 * hh + (2 * hh + 1) + 1)

/-- **The forms `B^{(l)}` along `σ`**: `Bseq_agree` for configurations and `1`-forms which agree along `σ` on fine boxes, for
`σ = 1` or under `RemBox`. -/
lemma Bseq_agreeP {σ : Equiv.Perm (Fin 4)} (U : Config N (nn hh m k 0)) (U' : Config N (nn hh m' k' 0))
    (B : Form1 N (nn hh m k 0)) (B' : Form1 N (nn hh m' k' 0)) :
    ∀ (l : ℕ), l ≤ k → l ≤ k' → ∀ (y : Site (nn hh m k l)) (y' : Site (nn hh m' k' l)) (R : ℕ),
      AgreeP σ U U' (upN hh m k l y) (upN hh m' k' l y') (radL hh l R) →
      (∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL hh l R : ℤ)) → ∀ μ,
        B' (σ μ) (ofs (upN hh m' k' l y') (v ∘ σ.symm)) = B μ (ofs (upN hh m k l y) v)) →
      (σ = 1 ∨ RemBox hh m k U B l y R) →
      ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ κ,
        Bseq hh m' k' allN logS U' B' l (σ κ) (ofs y' (v ∘ σ.symm)) = Bseq hh m k allN logS U B l κ (ofs y v)
  | 0, _, _, y, y', R, _, hA, _, v, hv, κ => hA v hv κ
  | l + 1, hl, hl', y, y', R, hU, hA, hg, v, hv, κ => by
    obtain ⟨R₂, hR₂⟩ : ∃ R₂, R₂ = (2 * hh + 1) * R + 5 * hh + (2 * hh + 1) + 1 := ⟨_, rfl⟩
    have hQ := Bseq_agreeP U U' B B' l (by omega) (by omega) (up hh m k l y) (up hh m' k' l y') R₂ (by rw [hR₂]; exact hU) (by rw [hR₂]; exact hA)
      (hg.imp id fun hg => by rw [hR₂]; exact hg.2)
    have hM := Mpow_agreeP hh allN logS U U' l (by omega) (by omega) (up hh m k l y) (up hh m' k' l y') R₂ (by rw [hR₂]; exact hU)
    show relLog (Mpow hh m' k' allN logS U' l) (Bseq hh m' k' allN logS U' B' l) (up hh m' k' l (ofs y' (v ∘ σ.symm))) (σ κ) hh =
      relLog (Mpow hh m k allN logS U l) (Bseq hh m k allN logS U B l) (up hh m k l (ofs y v)) κ hh
    rw [up_ofs hh m' k' l (by omega), up_ofs hh m k l (by omega)]
    have hL : (0 : ℤ) ≤ Lz hh := by unfold Lz; omega
    have hv2 : ∀ i, |Lz hh * v i| ≤ (((2 * hh + 1) * R : ℕ) : ℤ) := fun i => by
      rw [abs_mul, abs_of_nonneg hL]
      refine (mul_le_mul_of_nonneg_left (hv i) hL).trans (le_of_eq ?_)
      unfold Lz; push_cast; ring
    have hw : ∀ i, |Lz hh * v i| + ((7 * hh + 2 : ℕ) : ℤ) ≤ (R₂ : ℤ) := fun i => by
      have h1 := hv2 i
      rw [hR₂]
      push_cast at h1 ⊢
      linarith only [h1]
    refine relLog_agreeP (hM.shift (fun i => Lz hh * v i) _ hw) (fun w hw' μ => ?_) κ hh le_rfl
      (hg.imp id fun hg => ⟨hg.1 _ fun i => ?_, ?_⟩)
    · rw [ofs_ofs, ofs_ofs]
      refine hQ (fun i => Lz hh * v i + w i) (fun i => ?_) μ
      have h1 := hw i
      have h2 := hw' i
      exact (abs_add_le _ _).trans (by omega)
    · unfold cPlus
      rw [ofs_ofs]
      refine hg.1 _ fun i => ?_
      have h1 := hv2 i
      have hc : |(Pi.single κ ((2 * hh + 1 : ℕ) : ℤ) : Fin 4 → ℤ) i| ≤ ((2 * hh + 1 : ℕ) : ℤ) := by
        by_cases hi : i = κ
        · subst hi; rw [Pi.single_eq_same, abs_of_nonneg (Int.natCast_nonneg _)]
        · rw [Pi.single_eq_of_ne hi, abs_zero]; positivity
      rw [Pi.add_apply]
      exact (abs_add_le _ _).trans (by push_cast at h1 hc ⊢; linarith only [h1, hc])
    · have h1 := hv2 i
      push_cast at h1 ⊢
      linarith only [h1, Int.natCast_nonneg hh]

/-- `Bseq_agreeP` for two equal values of `h`. -/
lemma Bseq_agreeP₂ {σ : Equiv.Perm (Fin 4)} (hh hh' : ℕ) (hhh : hh' = hh) {m k m' k' : ℕ}
    (U : Config N (nn hh m k 0)) (U' : Config N (nn hh' m' k' 0)) (B : Form1 N (nn hh m k 0))
    (B' : Form1 N (nn hh' m' k' 0)) (l : ℕ) (hl : l ≤ k) (hl' : l ≤ k')
    (y : Site (nn hh m k l)) (y' : Site (nn hh' m' k' l)) (R : ℕ)
    (hU : AgreeP σ U U' (upN hh m k l y) (upN hh' m' k' l y') (radL hh l R))
    (hA : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL hh l R : ℤ)) → ∀ μ,
      B' (σ μ) (ofs (upN hh' m' k' l y') (v ∘ σ.symm)) = B μ (ofs (upN hh m k l y) v))
    (hg : σ = 1 ∨ RemBox hh m k U B l y R)
    (v : Fin 4 → ℤ) (hv : ∀ i, |v i| ≤ (R : ℤ)) (κ : Fin 4) :
    Bseq hh' m' k' allN logS U' B' l (σ κ) (ofs y' (v ∘ σ.symm)) = Bseq hh m k allN logS U B l κ (ofs y v) := by
  subst hh'
  exact Bseq_agreeP hh U U' B B' l hl hl' y y' R hU hA hg v hv κ

/-- The levels below the points of a fine box: at the level `l` the condition `LevGood` on the fine box of the radius
`radL_{l+1} R` around `y` holds at the points of the level within the next radius. -/
lemma levGood_box {U : Config N (nn hh m k 0)} {l : ℕ} (hl : l + 1 ≤ k) {y : Site (nn hh m k (l + 1))} {R : ℕ}
    (hg : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL hh (l + 1) R : ℤ)) → LevGood hh m k U (ofs (upN hh m k (l + 1) y) v) (l + 1))
    {w : Fin 4 → ℤ} (hw : ∀ i, |w i| ≤ (((2 * hh + 1) * R + 5 * hh + (2 * hh + 1) + 1 : ℕ) : ℤ)) :
    GoodAt (Mpow hh m k allN logS U l) (ofs (up hh m k l y) w) hh ∧
      ∀ κ, LoopsGood (Mpow hh m k allN logS U l) (ofs (up hh m k l y) w) κ hh := by
  have hL : (0 : ℤ) ≤ Lz hh := by unfold Lz; omega
  refine hg (fun i => Lz hh ^ l * w i) (fun i => ?_) l (Nat.lt_succ_self l) _ (upN_ofs_Lz hh m k l (by omega) _ _)
  have h1 := pow_mul_le_radL hh l ((2 * hh + 1) * R + 5 * hh + (2 * hh + 1) + 1)
  have h2 : (0 : ℤ) ≤ Lz hh ^ l := pow_nonneg hL l
  rw [abs_mul, abs_of_nonneg h2]
  refine (mul_le_mul_of_nonneg_left (hw i) h2).trans ?_
  have h3 : Lz hh ^ l * (((2 * hh + 1) * R + 5 * hh + (2 * hh + 1) + 1 : ℕ) : ℤ) =
      (((2 * hh + 1) ^ l * ((2 * hh + 1) * R + 5 * hh + (2 * hh + 1) + 1) : ℕ) : ℤ) := by unfold Lz; push_cast; ring
  rw [h3]
  exact_mod_cast h1

/-- **The cone condition of the averages at the bonds of a box** from `LevGood` on the fine box. -/
lemma cone_of_levGood (U : Config N (nn hh m k 0)) :
    ∀ (l : ℕ), l ≤ k → ∀ (y : Site (nn hh m k l)) (R : ℕ),
      (∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL hh l R : ℤ)) → LevGood hh m k U (ofs (upN hh m k l y) v) l) →
      ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ κ, MeanTransportsConeBond hh m k allN logS U l κ (ofs y v)
  | 0, _, _, _, _, _, _, _ => trivial
  | l + 1, hl, y, R, hg, v, hv, κ => by
    have hL : (0 : ℤ) ≤ Lz hh := by unfold Lz; omega
    have hv2 : ∀ i, |Lz hh * v i| ≤ (((2 * hh + 1) * R : ℕ) : ℤ) := fun i => by
      rw [abs_mul, abs_of_nonneg hL]
      refine (mul_le_mul_of_nonneg_left (hv i) hL).trans (le_of_eq ?_)
      unfold Lz; push_cast; ring
    have hsh : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ ((3 * hh + 1 : ℕ) : ℤ)) → ∀ i,
        |Lz hh * v i + w i| ≤ (((2 * hh + 1) * R + 5 * hh + (2 * hh + 1) + 1 : ℕ) : ℤ) := fun w hw i => by
      have h1 := hv2 i
      have h2 := hw i
      refine (abs_add_le _ _).trans ?_
      push_cast at h1 h2 ⊢
      linarith only [h1, h2, Int.natCast_nonneg hh]
    have hc : ∀ i, |(Pi.single κ ((2 * hh + 1 : ℕ) : ℤ) : Fin 4 → ℤ) i| ≤ ((3 * hh + 1 : ℕ) : ℤ) := fun i => by
      by_cases hi : i = κ
      · subst hi; rw [Pi.single_eq_same, abs_of_nonneg (Int.natCast_nonneg _)]; push_cast; omega
      · rw [Pi.single_eq_of_ne hi, abs_zero]; positivity
    have h0 := levGood_box hh hl hg (hsh 0 fun i => by rw [Pi.zero_apply, abs_zero]; positivity)
    have h1 := levGood_box hh hl hg (hsh _ hc)
    have e0 : up hh m k l (ofs y v) = ofs (up hh m k l y) (fun i => Lz hh * v i) := up_ofs hh m k l (by omega) _ _
    have ez : (fun i => Lz hh * v i + (0 : Fin 4 → ℤ) i) = fun i => Lz hh * v i := by funext i; simp
    rw [ez] at h0
    refine ⟨?_, ?_, fun _ _ _ => trivial, ?_, fun ρ z hz => ?_⟩
    · rw [e0]; exact h0.1
    · rw [e0]; unfold cPlus; rw [ofs_ofs]; exact h1.1
    · rw [e0]; exact h0.2 κ
    · rw [e0] at hz
      have hz1 := StraightExtension.rep_bounds hz.1
      have e : z = ofs (up hh m k l y) (fun i => Lz hh * v i + rep (ofs (up hh m k l y) fun i => Lz hh * v i) hh z i) := by
        have h2 := StraightExtension.ofs_rep (ofs (up hh m k l y) fun i => Lz hh * v i) hh z
        rw [ofs_ofs] at h2
        exact h2.symm
      rw [e]
      refine cone_of_levGood U l (by omega) (up hh m k l y) _ (fun v hv => (hg v hv).mono (Nat.le_succ l)) _
        (hsh _ fun i => ?_) ρ
      have := hz1 i
      rw [abs_le]
      push_cast
      constructor <;> omega

/-- **`RemBox` holds for the `1`-forms near `0`** if `LevGood` holds on the fine box: the forms `B^{(l)}` tend to `0` there and the
independence of the first path persists. -/
lemma eventually_remBox (U : Config N (nn hh m k 0)) :
    ∀ (l : ℕ), l ≤ k → ∀ (y : Site (nn hh m k l)) (R : ℕ),
      (∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL hh l R : ℤ)) → LevGood hh m k U (ofs (upN hh m k l y) v) l) →
      ∀ᶠ B in nhds (0 : Form1 N (nn hh m k 0)), RemBox hh m k U B l y R
  | 0, _, _, _, _ => Filter.Eventually.of_forall fun _ => trivial
  | l + 1, hl, y, R, hg => by
    classical
    have hcone := cone_of_levGood hh U l (by omega) (up hh m k l y) _ (fun v hv => (hg v hv).mono (Nat.le_succ l))
    have hn : 4 * hh + 2 ≤ nn hh m k l := four_mul_add_two_le_nn hh m k l (by omega)
    have h1 : ∀ᶠ B in nhds (0 : Form1 N (nn hh m k 0)), ∀ z : Site (nn hh m k l),
        (∃ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (((2 * hh + 1) * R + (2 * hh + 1) : ℕ) : ℤ)) ∧ z = ofs (up hh m k l y) w) →
        GoodAt (moveC (Mpow hh m k allN logS U l) (Bseq hh m k allN logS U B l)) z hh := by
      refine Filter.eventually_all.2 fun z => ?_
      by_cases hz : ∃ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (((2 * hh + 1) * R + (2 * hh + 1) : ℕ) : ℤ)) ∧
          z = ofs (up hh m k l y) w
      swap
      · exact Filter.Eventually.of_forall fun _ h => absurd h hz
      obtain ⟨w, hw, rfl⟩ := hz
      -- `B^{(l)}` cut off outside the block of the point tends to `0`
      let F : Form1 N (nn hh m k 0) → Form1 N (nn hh m k l) := fun B ρ x =>
        if Bm (ofs (up hh m k l y) w) hh x then Bseq hh m k allN logS U B l ρ x else 0
      have hF0 : F 0 = 0 := by
        funext ρ x
        simp only [F, RemainderLink.Bseq_zero, Pi.zero_apply, ite_self]
      have hF : Filter.Tendsto F (nhds 0) (nhds 0) := by
        have h : ContinuousAt F 0 := by
          refine continuousAt_pi.2 fun ρ => continuousAt_pi.2 fun x => ?_
          by_cases hx : Bm (ofs (up hh m k l y) w) hh x
          · simp only [F, hx, ite_true]
            have hb := StraightExtension.rep_bounds (μ := 0) (Or.inl hx)
            have e : x = ofs (up hh m k l y) (fun i => w i + rep (ofs (up hh m k l y) w) hh x i) := by
              have h2 := StraightExtension.ofs_rep (ofs (up hh m k l y) w) hh x
              rw [ofs_ofs] at h2
              exact h2.symm
            have hc := hcone (fun i => w i + rep (ofs (up hh m k l y) w) hh x i) (fun i => by
              have h1 := hw i
              have h2 := hb i
              have h3 : |rep (ofs (up hh m k l y) w) hh x i| ≤ 3 * (hh : ℤ) + 1 := abs_le.2 ⟨by omega, h2.2⟩
              refine (abs_add_le _ _).trans ?_
              push_cast at h1 ⊢
              linarith only [h1, h3, Int.natCast_nonneg hh]) ρ
            rw [← e] at hc
            exact PairConcrete.continuousAt_Bseq U l (by omega) ρ x hc
          · simp only [F, hx, ite_false]
            exact continuousAt_const
        have h' := h.tendsto
        rwa [hF0] at h'
      have hgw := (levGood_box hh hl hg (w := w) fun i => (hw i).trans (by push_cast; linarith only [Int.natCast_nonneg hh])).1
      filter_upwards [hF.eventually (eventually_goodAt hgw)] with B hB _
      refine (goodAt_local hn fun μ x hx _ => ?_).1 hB
      unfold moveC
      simp only [F, hx, ite_true]
    filter_upwards [h1, eventually_remBox U l (by omega) (up hh m k l y) _ (fun v hv => (hg v hv).mono (Nat.le_succ l))]
      with B hB hB'
    exact ⟨fun w hw => ⟨(levGood_box hh hl hg fun i => (hw i).trans (by push_cast; linarith only [Int.natCast_nonneg hh])).1,
      hB _ ⟨w, hw, rfl⟩⟩, hB'⟩

end CompP

end GridMaps
end CoreLean
