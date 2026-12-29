module

public import CoreLean.PairConcrete
public import CoreLean.LevelsBridge
public import CoreLean.WilsonLoop.Lattice.ConfigCast

/-!
# The averages of the levels commute with the translations, at every configuration

The averages of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:average`,
`def:group-mean`, `eq:relative-average`, `def:operators`, `def:relative-average-order`) read a
configuration `V` of a lattice only through its transports along paths placed at the bond or the
site where they are evaluated.  A translation `θ : x ↦ x + t` maps these paths to the paths of the
translated bond, and `(θV)(θγ) = V(γ)` (`StraightExtension.hol_translate`).  So every average
commutes with the translations, **at every configuration and every form**, with no condition on
the logarithms: this is `lem:average`(iv) for the translations, which upstream proves for the
average itself (`AverageHolo.avgG_translate`, `avgLogZ_translate`), carried through the relative
average, its logarithm and its linear part, and through the averages of the levels.

The isometries with a reflection or a permutation of the axes are covered by upstream's
`RetainedSmallField.SignedPerm` (`relLog_config`, `Qcomp_config`, `Mpow_config`), under conditions
on the transports (`GoodAt`, the loops within `1/4` of `1`) that the translations do not need.

## Main definitions

* `CoreLean.StraightExtension.translateForm t`: the translation `B ↦ B(· - t)` of the `1`-forms,
  a continuous linear equivalence, the companion of upstream's `StraightExtension.translate` of
  the configurations.

## Main statements

* `CoreLean.RelativeAverage.trans_translate`, `siteFactor_translate`, `avgM_translate`,
  `relAvg_translate`, `relLog_translate`: the transports, the site factors, the average, the
  relative average `𝓜_V(B)` and `(1/i) Log 𝓜_V(B)` at the translated configuration, form and bond.
* `CoreLean.RelativeAverage.Qlin_translate`: the linear part `Q(V)` of the relative average.
* `CoreLean.MultiscaleAverages.Mcfg_translate`, `Mpow_translate`: the averaged configurations
  `M^j(U)` of the levels, for translations `t_j` of the levels with `L t_{j+1} = t_j`.  This
  subsumes upstream's `RetainedSmallField.SignedPerm.Mpow_translate` (`NearDataTrans.lean`), which
  is stated for `inN = True` and `log = LogM` and under the size condition `hn` on the lattices.
* `CoreLean.MultiscaleAverages.Qstep_translate`, `Qcomp_translate`: the linear parts `Q_j(U)`.
* `CoreLean.RelativeAverage.blockAvg_translate`, `CoreLean.MultiscaleAverages.QpStep_translate`:
  the block averages `Q'(V)` of the `0`-forms.
* `CoreLean.PairConcrete.Bseq_translate`: the dimensionless forms `B^{(j)}` of
  `def:relative-average-order`, for every form `B^{(0)}`.

## Implementation notes

* **The convention.**  The translate of a configuration is upstream's
  `StraightExtension.translate V t = V(· - t)`, the push-forward along `x ↦ x + t`, and that of a
  form is `translateForm t B = B(· - t)`; they are compatible with the moved configurations
  (`AverageHolo.translate_moveC`).
* **Every `inN` and `log`.**  The averages of the levels are stated for upstream's general
  averages `avgG inN log`, the translations commuting with each of them.

## References

* Core, `lem:average`(iv), `def:group-mean`, `eq:site-factor`, `eq:relative-average`,
  `eq:linear-part`, `eq:composite-linear-part`, `def:relative-average-order`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open StraightExtension

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace StraightExtension

variable {n : ℕ}

/-- **The translation of the `1`-forms**, `B ↦ B(· - t)`, the push-forward along `x ↦ x + t`, as
a continuous linear equivalence. -/
def translateForm (t : Site n) : Form1 N n ≃L[ℂ] Form1 N n where
  toFun B ρ z := B ρ (z - t)
  invFun B ρ z := B ρ (z + t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv B := by funext ρ z; simp
  right_inv B := by funext ρ z; simp
  continuous_toFun := continuous_pi fun ρ ↦ continuous_pi fun z ↦
    (continuous_apply (z - t)).comp (continuous_apply ρ)
  continuous_invFun := continuous_pi fun ρ ↦ continuous_pi fun z ↦
    (continuous_apply (z + t)).comp (continuous_apply ρ)

@[simp]
theorem translateForm_apply (t : Site n) (B : Form1 N n) (ρ : Fin 4) (z : Site n) :
    translateForm t B ρ z = B ρ (z - t) :=
  rfl

@[simp]
theorem translateForm_symm_apply (t : Site n) (B : Form1 N n) (ρ : Fin 4) (z : Site n) :
    (translateForm t).symm B ρ z = B ρ (z + t) :=
  rfl

/-- The configuration moved by a translated form from a translated configuration is the translate
of the moved configuration (upstream's `AverageHolo.translate_moveC`). -/
theorem translate_moveC_translateForm [NeZero n] (V : Config N n) (B : Form1 N n) (t : Site n) :
    AverageHolo.moveC (translate V t) (translateForm t B) = translate (AverageHolo.moveC V B) t :=
  (AverageHolo.translate_moveC V B t).symm

end StraightExtension

/-- The transport of a translate along an equality of sizes is the translate of the transport by
the transported vector. -/
theorem Config.cast_translate {n n' : ℕ} (h : n = n') (U : Config N n) (t : Site n) :
    (translate U t).cast h = translate (U.cast h) (t.cast h) := by
  subst h
  rfl

namespace RelativeAverage

open BlockPaths AverageHolo

variable {n : ℕ}

variable [NeZero n]

/-! ### The transports, the site factors and the relative average -/

/-- The transports along the paths of `𝐆(y, x)` at the translated configuration and site. -/
theorem holG_translate (V : Config N n) (t y : Site n) (h : ℕ) (x : Pts h) (Γ : Ords (offP h x)) :
    holG (translate V t) (y + t) h x Γ = holG V y h x Γ := by
  rw [holG, holG, stair_translate, hol_translate]

theorem expsG_translate (V : Config N n) (t y : Site n) (h : ℕ) (x : Pts h) :
    expsG (translate V t) (y + t) h x = expsG V y h x := by
  funext i
  simp only [expsG, holG_translate]

/-- **The transports commute with the translations** (`def:group-mean`(ii)): `(θV)(y + t, x) =
V(y, x)`, for every configuration. -/
theorem trans_translate (V : Config N n) (t y : Site n) (h : ℕ) (x : Pts h) :
    trans (translate V t) (y + t) h x = trans V y h x := by
  simp only [trans, expsG_translate, holG_translate]

/-- **The block averages of the `0`-forms commute with the translations** (`eq:block-average`):
`(Q'(θV)(θλ))(y + t) = (Q'(V)λ)(y)`, for every configuration. -/
theorem blockAvg_translate (V : Config N n) (lam : Site n → Mat) (t y : Site n) (h : ℕ) :
    blockAvg (translate V t) (fun x ↦ lam (x - t)) (y + t) h = blockAvg V lam y h := by
  simp only [blockAvg, trans_translate, ofs_add_base, add_sub_cancel_right]

/-- **The site factors commute with the translations** (`eq:site-factor`). -/
theorem siteFactor_translate (V : Config N n) (B : Form1 N n) (t y : Site n) (h : ℕ) :
    siteFactor (translate V t) (translateForm t B) (y + t) h = siteFactor V B y h := by
  simp only [siteFactor, translate_moveC_translateForm, trans_translate]

/-- **The average commutes with the translations** (`lem:average`(iv); upstream's
`AverageHolo.avgLogZ_translate`). -/
theorem avgM_translate (V : Config N n) (t y : Site n) (μ : Fin 4) (h : ℕ) :
    avgM (translate V t) (y + t) μ h = avgM V y μ h := by
  simp only [avgM, avgLogU_eq_avgLogZ]
  exact avgLogZ_translate V t y μ _ _ _

omit [NeZero n] in
theorem cPlus_add (y t : Site n) (μ : Fin 4) (h : ℕ) : cPlus (y + t) μ h = cPlus y μ h + t :=
  ofs_add_base y t _

/-- **The relative average commutes with the translations** (`eq:relative-average`):
`𝓜_{θV}(θB)(θc) = 𝓜_V(B)(c)`, for every configuration and every form. -/
theorem relAvg_translate (V : Config N n) (B : Form1 N n) (t y : Site n) (μ : Fin 4) (h : ℕ) :
    relAvg (translate V t) (translateForm t B) (y + t) μ h = relAvg V B y μ h := by
  simp only [relAvg, siteFactor_translate, translate_moveC_translateForm, avgM_translate, cPlus_add]

/-- **`(1/i) Log 𝓜` commutes with the translations**, for every configuration and every form. -/
theorem relLog_translate (V : Config N n) (B : Form1 N n) (t y : Site n) (μ : Fin 4) (h : ℕ) :
    relLog (translate V t) (translateForm t B) (y + t) μ h = relLog V B y μ h := by
  simp only [relLog, relAvg_translate]

/-- **The linear part of the relative average commutes with the translations** (`eq:linear-part`):
`Q(θV)(θc)(θB) = Q(V)(c)B`.  It is the derivative at `0` of `(1/i) Log 𝓜`, which commutes with the
translations everywhere (`relLog_translate`); no differentiability is needed. -/
theorem Qlin_translate (V : Config N n) (B : Form1 N n) (t y : Site n) (μ : Fin 4) (h : ℕ) :
    Qlin (translate V t) (y + t) μ h (translateForm t B) = Qlin V y μ h B := by
  have e : (fun B ↦ relLog (translate V t) B (y + t) μ h) ∘ translateForm t =
      fun B ↦ relLog V B y μ h :=
    funext fun B ↦ relLog_translate V B t y μ h
  have hd := (translateForm t).comp_right_fderiv
    (f := fun B ↦ relLog (translate V t) B (y + t) μ h) (x := (0 : Form1 N n))
  rw [e, map_zero] at hd
  simp only [Qlin, FunLike.coe_smul, Pi.smul_apply, hd]
  rfl

end RelativeAverage

/-! ### The averages of the levels -/

namespace MultiscaleAverages

open RelativeAverage

variable (h m k : ℕ) (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
  (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)

theorem up_eq_up_sub_add {j : ℕ} (hj : j < k) (y t : Site (nn h m k (j + 1))) :
    up h m k j y = up h m k j (y - t) + up h m k j t := by
  rw [← LevelsBridge.up_add h m k j hj, sub_add_cancel]

/-- **The average of a level commutes with the translations** (`lem:average`(iv)): `M(θ_jV) =
θ_{j+1}M(V)` for the translation `θ_{j+1}` by `t` of `T^{(j+1)}` and `θ_j` by `L t` of `T^{(j)}`. -/
theorem Mcfg_translate {j : ℕ} (hj : j < k) (t : Site (nn h m k (j + 1)))
    (V : Config N (nn h m k j)) :
    Mcfg h m k inN log j (translate V (up h m k j t)) = translate (Mcfg h m k inN log j V) t := by
  funext κ y
  change AverageHolo.avgG inN log (translate V (up h m k j t)) (up h m k j y) κ h (2 * h + 1) =
    AverageHolo.avgG inN log V (up h m k j (y - t)) κ h (2 * h + 1)
  rw [up_eq_up_sub_add h m k hj y t]
  exact AverageHolo.avgG_translate inN log V _ _ κ h _

/-- **The averaged configurations commute with the translations**: for translations `t_j` of the
levels `j ≤ J ≤ k` with `L t_{j+1} = t_j`, `M^j(θ_0U) = θ_jM^j(U)`, for every configuration.  This
subsumes upstream's `RetainedSmallField.SignedPerm.Mpow_translate`: it holds for every `inN` and
`log`, with no condition on the sizes of the lattices. -/
theorem Mpow_translate {J : ℕ} (hJ : J ≤ k) (t : ∀ j, Site (nn h m k j))
    (ht : ∀ j < J, up h m k j (t (j + 1)) = t j) (U : Config N (nn h m k 0)) :
    ∀ j ≤ J, Mpow h m k inN log (translate U (t 0)) j = translate (Mpow h m k inN log U j) (t j)
  | 0, _ => rfl
  | j + 1, hj => by
    rw [Mpow, Mpow, Mpow_translate hJ t ht U j (by omega), ← ht j (by omega)]
    exact Mcfg_translate h m k inN log (by omega) _ _

/-- **The linear part of a level commutes with the translations**: `Q(θ_jV)(θ_jB) =
θ_{j+1}(Q(V)B)` (`Qlin_translate`). -/
theorem Qstep_translate {j : ℕ} (hj : j < k) (t : Site (nn h m k (j + 1)))
    (V : Config N (nn h m k j)) (B : Form1 N (nn h m k j)) :
    Qstep h m k j (translate V (up h m k j t)) (translateForm (up h m k j t) B) =
      translateForm t (Qstep h m k j V B) := by
  funext κ y
  simp only [Qstep_apply, translateForm_apply]
  rw [up_eq_up_sub_add h m k hj y t]
  exact Qlin_translate V B _ _ κ h

/-- **The block average of a level commutes with the translations**: `Q'(θ_jV)(θ_jλ) =
θ_{j+1}(Q'(V)λ)` (`blockAvg_translate`). -/
theorem QpStep_translate {j : ℕ} (hj : j < k) (t : Site (nn h m k (j + 1)))
    (V : Config N (nn h m k j)) (lam : Form0 N (nn h m k j)) :
    SequenceOperators.QpStep h m k j (translate V (up h m k j t)) (fun x ↦ lam (x - up h m k j t)) =
      fun y ↦ SequenceOperators.QpStep h m k j V lam (y - t) := by
  funext y
  simp only [SequenceOperators.QpStep_apply]
  rw [up_eq_up_sub_add h m k hj y t]
  exact blockAvg_translate V lam _ _ h

/-- **The composite linear parts commute with the translations** (`eq:composite-linear-part`): for
translations `t_j` of the levels `j ≤ J ≤ k` with `L t_{j+1} = t_j`, `Q_j(θ_0U)(θ_0A) =
θ_j(Q_j(U)A)`, for every configuration. -/
theorem Qcomp_translate {J : ℕ} (hJ : J ≤ k) (t : ∀ j, Site (nn h m k j))
    (ht : ∀ j < J, up h m k j (t (j + 1)) = t j) (U : Config N (nn h m k 0))
    (A : Form1 N (nn h m k 0)) :
    ∀ j ≤ J, Qcomp h m k inN log (translate U (t 0)) j (translateForm (t 0) A) =
      translateForm (t j) (Qcomp h m k inN log U j A)
  | 0, _ => rfl
  | j + 1, hj => by
    rw [Qcomp_succ, Qcomp_succ, LinearMap.comp_apply, LinearMap.comp_apply,
      Qcomp_translate hJ t ht U A j (by omega), Mpow_translate h m k inN log hJ t ht U j (by omega),
      ← ht j (by omega)]
    exact Qstep_translate h m k (by omega) _ _ _

end MultiscaleAverages

namespace PairConcrete

open RelativeAverage MultiscaleAverages

variable (h m k : ℕ) (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
  (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)

/-- **The dimensionless forms of the levels commute with the translations**
(`def:relative-average-order`): for translations `t_j` of the levels `j ≤ J ≤ k` with
`L t_{j+1} = t_j`, `B^{(j)}(θ_0U, θ_0B₀) = θ_jB^{(j)}(U, B₀)`, for every configuration and every
form `B₀` (`relLog_translate`, `Mpow_translate`). -/
theorem Bseq_translate {J : ℕ} (hJ : J ≤ k) (t : ∀ j, Site (nn h m k j))
    (ht : ∀ j < J, up h m k j (t (j + 1)) = t j) (U : Config N (nn h m k 0))
    (B0 : Form1 N (nn h m k 0)) :
    ∀ j ≤ J, Bseq h m k inN log (translate U (t 0)) (translateForm (t 0) B0) j =
      translateForm (t j) (Bseq h m k inN log U B0 j)
  | 0, _ => rfl
  | j + 1, hj => by
    funext κ y
    simp only [Bseq, translateForm_apply]
    rw [Bseq_translate hJ t ht U B0 j (by omega),
      Mpow_translate h m k inN log hJ t ht U j (by omega), ← ht j (by omega),
      up_eq_up_sub_add h m k (by omega) y (t (j + 1))]
    exact relLog_translate _ _ _ _ κ h

end PairConcrete

end CoreLean
