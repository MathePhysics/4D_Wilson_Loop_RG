module

public import CoreLean.WilsonLoop.Core.PlainCovariance

/-!
# The two linear parts of the relative average on the levels

Core `prop:relative-average`(iii): the linear parts of the plain and of the relative average
differ by a coarse gauge direction, `Q^{pl}(V) = Q(V) - D_{M(V)} Λ(V)` (upstream's
`RelativeAverage.two_linear_parts`), with `Λ(V)` the linear part of the logarithms of the site
factors.  This file reads it on the steps of upstream's tower and on the levels of the chain,
where it says that the step `Q̃_j` and the plain constraint `M` of the step `j + 1` differ by a
coarse gauge direction of the level `j + 1` (Supplement `S-sec:symbols` (ii),
`S-prop:current-terms`(b)), and on the Bloch blocks.

## Main definitions

* `MultiscaleAverages.QplStep`, `MultiscaleAverages.LamStep`: `Q^{pl}(V)` and `Λ(V)` at every
  coarse bond, respectively coarse site, of a step of the tower.

## Main statements

* `MultiscaleAverages.Qstep_sub_QplStep`: **`Q(V) - Q^{pl}(V) = D_{M(V)} Λ(V)`** at a
  configuration regular at the step.
* `MultiscaleAverages.unitQ_cast_apply_eq_QplStep`: the plain average `Q̃` of the unit lattice of
  `T^{(j+1)}` is `Q^{pl}` of the tower.
* `WilsonLoop.covariantDerivative_projL2`: the covariant derivative at a configuration with values
  in `G` commutes with the projection onto `𝔤`.
* `WilsonLoop.levelStepAt_sub_compressForm1L2_QplStep`: `Q̃(V) - L² Q^{pl}(V) = D̄ (L^{j+2} Λ(V))`
  on the `𝔤`-valued forms.
* `WilsonLoop.ZeroCouplingSetting.levelPlainStep_eq_compressForm1L2_QplStep`: the plain constraint
  `M` of the step `j + 1` is `L² Q^{pl}(M^j(U))`.
* `WilsonLoop.ZeroCouplingSetting.chainLevelStep_sub_levelPlainStep`:
  **`Q̃_j - M = D̄_{j+1} (L^{j+2} Λ(M^j(U)))`**.
* `WilsonLoop.ZeroCouplingSetting.levelBlochStep_sub_levelBlochPlainStep`: the same on the Bloch
  blocks.

## References

* Core `prop:relative-average`(iii), `def:relative-average`.
* Supplement `S-sec:symbols` (ii), `S-prop:current-terms` (step (b)).
-/

@[expose] public section

open Finset Function Representation
open CoreLean.MultiscaleAverages CoreLean.SequenceOperators CoreLean.RelativeAverage

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace MultiscaleAverages

variable (h m k : ℕ)

/-- **The linear part of the plain average** at every coarse bond of the step from `T^{(j)}`:
`(Q^{pl}(V) B)_κ(y) = Q^{pl}(V) B` at `(L y, κ)` (Core `def:relative-average`(iii); upstream's
`RelativeAverage.Qpl`), as `Qstep` is for the relative average. -/
def QplStep (j : ℕ) (V : Config N (nn h m k j)) :
    Form1 N (nn h m k j) →ₗ[ℂ] Form1 N (nn h m k (j + 1)) :=
  LinearMap.pi fun κ ↦ LinearMap.pi fun y ↦ (Qpl V (up h m k j y) κ h).toLinearMap

/-- **The linear part `Λ(V)` of the logarithms of the site factors** at every coarse site of the
step from `T^{(j)}`: `(Λ(V) B)(y) = Λ(V) B` at `L y` (Core `prop:relative-average`(iii); upstream's
`RelativeAverage.Lam`). -/
def LamStep (j : ℕ) (V : Config N (nn h m k j)) :
    Form1 N (nn h m k j) →ₗ[ℂ] Form0 N (nn h m k (j + 1)) :=
  LinearMap.pi fun y ↦ (Lam V (up h m k j y) h).toLinearMap

variable {h m k}

@[simp]
theorem QplStep_apply (j : ℕ) (V : Config N (nn h m k j)) (B : Form1 N (nn h m k j)) (κ : Fin 4)
    (y : Site (nn h m k (j + 1))) : QplStep h m k j V B κ y = Qpl V (up h m k j y) κ h B :=
  rfl

@[simp]
theorem LamStep_apply (j : ℕ) (V : Config N (nn h m k j)) (B : Form1 N (nn h m k j))
    (y : Site (nn h m k (j + 1))) : LamStep h m k j V B y = Lam V (up h m k j y) h B :=
  rfl

/-- **`Q(V) - Q^{pl}(V) = D_{M(V)} Λ(V)`** (Core `prop:relative-average`(iii); upstream's
`RelativeAverage.two_linear_parts`): at a configuration regular at the step, on the domain `inN`
of whose group mean `log` is the series, the linear parts of the relative and of the plain average
differ by the covariant derivative of `T^{(j+1)}` at the spacing `L` at the average `M(V)` of the
linear part `Λ(V)` of the logarithms of the site factors. -/
theorem Qstep_sub_QplStep {inN : GLN → Prop} {log : GLN → Mat} {G : GaugeGroup N} {j : ℕ}
    (hj : j < k) {V : Config N (nn h m k j)} (hV : IsRegularStep G inN h j V)
    (hlog : ∀ W : GLN, inN W → log W = LogM (W : Mat)) :
    Qstep h m k j V - QplStep h m k j V =
      D0L ((2 * h + 1 : ℕ) : ℂ) (Mcfg h m k inN log j V) ∘ₗ LamStep h m k j V := by
  refine LinearMap.ext fun B ↦ funext fun κ ↦ funext fun y ↦ ?_
  have hplus : cPlus (up h m k j y) κ h = up h m k j (y + unit _ κ) :=
    SFCov.ofs_up_single h m k j hj y κ
  rw [LinearMap.sub_apply, Pi.sub_apply, Pi.sub_apply, Qstep_apply, QplStep_apply,
    two_linear_parts (hV.goodAt y) (hplus ▸ hV.goodAt _) (hV.loopsGood y κ),
    sub_apply, sub_sub_cancel, LinearMap.comp_apply, D0L_eq_smul_Dfine]
  simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, AdL_apply, Pi.smul_apply,
    Dfine, LamStep_apply, Mcfg_apply_eq_avgM_of_loopsIn (hV.loopsIn y κ) hlog, hplus]

/-- **The plain average of the unit lattice of `T^{(j+1)}` is that of upstream's tower** (Core
`def:unit-average`(i)): for `L = 2h + 1`, read on the unit lattice of a lattice `Site c` equal to
`T^{(j+1)}`, along `e : T^{(j)} = L c`, at a bond whose loops lie strictly inside the ball of
radius `r`, `Q̃(V)` is `Q^{pl}(V)` at `up y` (`unitQ_apply_eq_Qpl`, `up_eq_cast_scaleSite`). -/
theorem unitQ_cast_apply_eq_QplStep {L c : ℕ} [NeZero c] [NeZero (L * c)] {r : ℝ}
    (hL : L = 2 * h + 1) {j : ℕ} (hj : j < k) (e : nn h m k j = L * c)
    (ec : c = nn h m k (j + 1)) (V : Config N (nn h m k j)) {μ : Fin 4} {y : Site c}
    (hV : (V.cast e).AvgLoopsLtAt r L μ y) (B : Form1 N (nn h m k j)) :
    WilsonLoop.unitQ r L (V.cast e) (Form1.cast e B) μ y = QplStep h m k j V B μ (y.cast ec) := by
  rw [WilsonLoop.unitQ_apply_eq_Qpl (hL ▸ odd_two_mul_add_one h) hV, QplStep_apply]
  obtain rfl : h = L / 2 := by omega
  subst ec
  rw [Site.cast_rfl, WilsonLoop.up_eq_cast_scaleSite hL hj e.symm,
    ← RelativeAverage.Qpl_cast e V, Site.cast_cast_symm]

end MultiscaleAverages

namespace WilsonLoop

open GaugeGroup

variable {G : GaugeGroup N} {hG : G.LieInput}

/-- **The covariant derivative commutes with the projection onto `𝔤`** at a configuration with
values in `G` and a real spacing: `D_{a, V} (proj λ) = proj (D_{a, V} λ)` for every matrix-valued
`0`-form `λ`, `Ad_{V_μ(x)}` commuting with the orthogonal projection onto `𝔤` (`proj_Ad`). -/
theorem covariantDerivative_projL2 {n : ℕ} [NeZero n] {V : Config N n}
    (hV : LatticeKappa.IsGField G V) (a : ℝ) (lam : Form0 N n) :
    covariantDerivative hG (a : ℂ) V (LieSpace.projL2 hG _ lam) =
      LieSpace.projForm1L2 hG n (D0L (a : ℂ) V lam) := by
  refine PiLp.ext fun c ↦ ?_
  simp only [covariantDerivative, LieSpace.compressForm01L2, LinearMap.comp_apply,
    LinearMap.coe_restrictScalars, D0L_eq_smul_Dfine, ← Complex.ofReal_inv, Complex.coe_smul,
    map_smul, PiLp.smul_apply, LieSpace.ofLp_projForm1L2_apply, Dfine, map_sub,
    LieSpace.proj_Ad (hV c.1 c.2), LieSpace.valL2_apply, LieSpace.ofLp_projL2_apply,
    LieSpace.proj_val]

variable {h m k : ℕ}

/-- **`Q̃(V) - L² Q^{pl}(V) = D̄ (L^{j+2} Λ(V))`** on the `𝔤`-valued `ℓ²` forms (Core
`prop:relative-average`(iii), `Q^{pl} = Q - D_{M(V)} Λ`, in the normalisation `L² Q` of the steps
of the levels): at a configuration `V` of the level `j` regular at the step, whose average `M(V)`
has its values in `G`, the step `Q̃(V)` minus the compression of `L² Q^{pl}(V)` is the covariant
derivative of `T^{(j+1)}` at `M(V)`, at the spacing `L^{j+1}` (the coarse gauge action `D̄_{j+1}` at
`V = M^j(U)`), after the compression of `L^{j+2} Λ(V)` (`MultiscaleAverages.Qstep_sub_QplStep`,
`covariantDerivative_projL2`). -/
theorem levelStepAt_sub_compressForm1L2_QplStep {inN : GLN → Prop} {log : GLN → Mat} {j : ℕ}
    (hj : j < k) {V : Config N (nn h m k j)} (hV : IsRegularStep G inN h j V)
    (hlog : ∀ W : GLN, inN W → log W = LogM (W : Mat))
    (hM : LatticeKappa.IsGField G (Mcfg h m k inN log j V)) :
    levelStepAt hG h m k j V - LieSpace.compressForm1L2 hG
        ((((2 * h + 1 : ℕ) : ℂ) ^ 2 • QplStep h m k j V).restrictScalars ℝ) =
      covariantDerivative hG (((2 * h + 1 : ℕ) : ℂ) ^ (j + 1)) (Mcfg h m k inN log j V) ∘ₗ
        (((2 * h + 1 : ℕ) : ℝ) ^ (j + 2) • (LieSpace.projL2 hG _ ∘ₗ
          (LamStep h m k j V).restrictScalars ℝ ∘ₗ LieSpace.valForm1L2 hG _)) := by
  refine LinearMap.ext fun f ↦ ?_
  have hQ := congrArg (fun T ↦ ((((2 * h + 1 : ℕ) : ℂ) ^ 2) • T) (LieSpace.valForm1L2 hG _ f))
    (Qstep_sub_QplStep hj hV hlog)
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_sub] at hQ
  simp only [LinearMap.sub_apply, levelStepAt, LieSpace.compressForm1L2, LinearMap.comp_apply,
    LinearMap.coe_restrictScalars, LinearMap.smul_apply, ← map_sub, hQ]
  set lam := LamStep h m k j V (LieSpace.valForm1L2 hG _ f)
  rw [← (LieSpace.projL2 hG _).map_smul, show (((2 * h + 1 : ℕ) : ℂ) ^ (j + 1)) =
      ((((2 * h + 1 : ℕ) : ℝ) ^ (j + 1) : ℝ) : ℂ) by push_cast; rfl,
    covariantDerivative_projL2 hM]
  congr 1
  rw [LinearMap.map_smul_of_tower, D0L_eq_smul_Dfine, D0L_eq_smul_Dfine, ← Complex.coe_smul,
    smul_smul, smul_smul]
  congr 1
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_natCast]
  field_simp
  ring

/-! ### The levels of the chain -/

namespace ZeroCouplingSetting

variable [NeZero N] [CompactSpace G.carrier] {L : ℕ} {P : ZeroCouplingSetting G L} {n m j : ℕ}
  {hj : j ≤ n}

/-- **The plain constraint of the step `j + 1` is `L² Q^{pl}(M^j(U))`** compressed to `𝔤` (Core
`def:unit-average`(i), `def:relative-average`(iii)): at a configuration whose configuration
`V^{(j)}` of the level has the loops of all its bonds strictly inside the ball of radius `r`, the
plain constraint `M` (`levelPlainStep`), read on the lattices `T^{(j)}`, `T^{(j+1)}` of the tower,
is the compression of `L²` times the linear part of the plain average at `M^j(U)`, in the
normalisation of the steps `Q̃_j` (`levelStepAt`;
`MultiscaleAverages.unitQ_cast_apply_eq_QplStep`). -/
theorem levelPlainStep_eq_compressForm1L2_QplStep {U : Config N (P.chainScales n m).size}
    (hV : (P.levelUnitData n m j hj U).config.AvgLoopsLtIn P.r (P.chainScales n m).L) :
    P.levelPlainStep n m j hj U = LieSpace.compressForm1L2 _
      ((((2 * (P.chainScales n m).blockRadius + 1 : ℕ) : ℂ) ^ 2 •
        QplStep (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k j
          (P.chainLevelConfig n m U j)).restrictScalars ℝ) := by
  have hk : j < (P.chainScales n m).k := P.le_chainScales_k m (Nat.succ_le_succ hj)
  have e : P.levelSize n m (j + 1) = (P.chainScales n m).cellNum (j + 1) :=
    P.levelSize_eq_cellNum (Nat.succ_le_succ hj)
  refine LinearMap.ext fun f ↦ PiLp.ext fun ⟨κ, y⟩ ↦ ?_
  have hc : ((κ, y.cast e) : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1))) ∈
      (P.levelUnitData n m j hj U).sets.coarse := by
    rw [levelUnitData_sets, coarse_levelSets]
    exact mem_univ _
  have hl : (P.levelPlainStep n m j hj U f).ofLp (κ, y) = (L : ℝ) •
      ((P.levelUnitData n m j hj U).unitConstraintL2 _
        ((P.levelUnitForm1L2 n m j hj).symm f)).ofLp ⟨_, hc⟩ :=
    rfl
  have hL := (P.chainScales n m).L_eq_two_mul_blockRadius_add_one
  rw [hl, UnitFormData.ofLp_unitConstraintL2_apply_of_fine_eq_univ (P.fine_levelSets n m j hj),
    LieSpace.castForm1L2_symm, LieSpace.valForm1L2_castForm1L2, Form1.castₗ_apply]
  dsimp only
  rw [smul_apply, Pi.smul_apply, Pi.smul_apply, levelUnitData_config, levelUnitData_r,
    MultiscaleAverages.unitQ_cast_apply_eq_QplStep hL hk _
      ((P.chainScales n m).cellNum_eq_nn (Nat.succ_le_of_lt hk))
      (P.chainLevelConfig n m U j) (hV κ (y.cast e)),
    Site.cast_cast, Site.cast_rfl, LieSpace.compressForm1L2, LinearMap.comp_apply,
    LinearMap.comp_apply, LieSpace.ofLp_projForm1L2_apply, LinearMap.coe_restrictScalars,
    LinearMap.smul_apply, Pi.smul_apply, Pi.smul_apply, ← hL, ← map_smul, ← Complex.coe_smul,
    smul_smul]
  congr 2
  rw [sq]
  push_cast
  rfl

/-- **`Q̃_j - M = D̄_{j+1} (L^{j+2} Λ(M^j(U)))`** (Core `prop:relative-average`(iii),
`Q^{pl} = Q - D_{M(V)} Λ`; Supplement `S-sec:symbols` (ii), `S-prop:current-terms`(b)): at a
configuration whose averaged configuration `M^j(U)` is regular at its step, whose configuration
`V^{(j)}` of the level has the loops of all its bonds strictly inside the ball of radius `r`, and
whose average `M^{j+1}(U)` has its values in `G`, the step `Q̃_j` and the plain constraint `M` of
the step `j + 1` differ by the coarse gauge action `D̄_{j+1}` of the level `j + 1` after the
compression of `L^{j+2} Λ(M^j(U))` (`levelStepAt_sub_compressForm1L2_QplStep`,
`levelPlainStep_eq_compressForm1L2_QplStep`). -/
theorem chainLevelStep_sub_levelPlainStep {U : Config N (P.chainScales n m).size}
    (hR : IsRegularStep G (Average.InBall P.r) (P.chainScales n m).blockRadius j
      (P.chainLevelConfig n m U j))
    (hV : (P.levelUnitData n m j hj U).config.AvgLoopsLtIn P.r (P.chainScales n m).L)
    (hM : LatticeKappa.IsGField G (P.chainLevelConfig n m U (j + 1))) :
    P.chainLevelStep n m U j - P.levelPlainStep n m j hj U =
      P.chainLevelGaugeAction n m U (j + 1) ∘ₗ ((L : ℝ) ^ (j + 2) •
        (LieSpace.projL2 _ _ ∘ₗ
          (LamStep (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k j
            (P.chainLevelConfig n m U j)).restrictScalars ℝ ∘ₗ
          LieSpace.valForm1L2 _ _)) := by
  have hL : (((2 * (P.chainScales n m).blockRadius + 1 : ℕ) : ℝ)) = L :=
    congrArg Nat.cast (P.chainScales n m).L_eq_two_mul_blockRadius_add_one.symm
  rw [levelPlainStep_eq_compressForm1L2_QplStep hV, ← hL]
  exact levelStepAt_sub_compressForm1L2_QplStep (P.le_chainScales_k m (Nat.succ_le_succ hj)) hR
    (fun _ _ ↦ rfl) hM

/-- **`Q̃_{j,O} - M_O = D̄_{j+1,O} (L^{j+2} Λ)_O` on the blocks** (Core
`prop:relative-average`(iii); Supplement `S-sec:symbols` (ii) and "Cosets"): at a configuration
invariant under the translations `T_p` of the kernel of `ψ₀`, with the conditions of
`chainLevelStep_sub_levelPlainStep`, on every block.  `D̄_{j+1}` commutes with `T_p`
(`isKerIntertwining_chainLevelGaugeAction`), so that the block of `D̄_{j+1} ∘ X` is the block of
`D̄_{j+1}` after that of `X`, for any `X`
(`IsKerIntertwining.blochBlockMap_comp_left`). -/
theorem levelBlochStep_sub_levelBlochPlainStep
    {ψ₀ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ}
    {U : Config N (P.chainScales n m).size} (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U y)
    (hR : IsRegularStep G (Average.InBall P.r) (P.chainScales n m).blockRadius j
      (P.chainLevelConfig n m U j))
    (hV : (P.levelUnitData n m j hj U).config.AvgLoopsLtIn P.r (P.chainScales n m).L)
    (hM : LatticeKappa.IsGField G (P.chainLevelConfig n m U (j + 1)))
    (O : Finset (AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ ⧸
      AddSubgroup.zmultiples ψ₀)) :
    P.levelBlochStep n m (P.towerTranslationHom n m) ψ₀ U j O -
        P.levelBlochPlainStep n m j hj ψ₀ O U =
      P.levelBlochGaugeAction n m (P.towerTranslationHom n m) ψ₀ U (j + 1) O ∘ₗ
        blochBlockMap _ _ ψ₀ ((L : ℝ) ^ (j + 2) •
          (LieSpace.projL2 _ _ ∘ₗ
            (LamStep (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k j
              (P.chainLevelConfig n m U j)).restrictScalars ℝ ∘ₗ
            LieSpace.valForm1L2 _ _)) O := by
  have hD : (siteTranslationRep (P.towerTranslationHom n m (j + 1))
      G.lieInput_of_compactSpace).IsKerIntertwining
        (bondTranslationRep (P.towerTranslationHom n m (j + 1)) G.lieInput_of_compactSpace) ψ₀
        (P.chainLevelGaugeAction n m U (j + 1)) :=
    P.isKerIntertwining_chainLevelGaugeAction (θ := AddMonoidHom.id _) hU (by omega)
  rw [levelBlochStep, levelBlochPlainStep, ← blochBlockMap_sub,
    chainLevelStep_sub_levelPlainStep hR hV hM,
    hD.blochBlockMap_comp_left isUnitary_siteTranslationRep isUnitary_bondTranslationRep]

end ZeroCouplingSetting

end WilsonLoop

end CoreLean
