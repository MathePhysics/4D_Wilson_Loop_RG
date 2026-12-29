module

public import CoreLean.WilsonLoop.Core.HessianNearOne
public import CoreLean.WilsonLoop.Core.LevelGaugeAverage
public import CoreLean.WilsonLoop.Core.LevelOperatorsNearOne
public import CoreLean.WilsonLoop.Core.SequenceAverageGradientOne
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Invariants
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Unitary

/-!
# The constant fields and the operators of the levels at the trivial configuration

Supplement `S-sec:symbols`, "Cosets": at `U = 1` the kernel of `D` consists of the constants, and
the harmonic `1`-forms are constant.  This file names the constant `𝔤`-valued fields of a torus,
`0`-forms (`LieSpace.constL2`) and `1`-forms (`LieSpace.constForm1L2`), identifies them with the
fields fixed by all the translations of the torus, and computes what the operators of the levels
at `U = 1` do to them:

* the gradient `D(1)` at any spacing kills the constant `0`-forms, and at a real spacing `a ≠ 0`
  they are its kernel (`ker_covariantDerivative_one`);
* its transpose kills the constant `1`-forms (`adjoint_covariantDerivative_one_constForm1L2`):
  `D(1)ᵀ` commutes with the translations, so it maps a constant `1`-form to a constant
  `0`-form `v`, and `‖v‖² = ⟨c, D(1) v⟩ = 0`;
* the coarse gauge averages `P̃_j(1) = L² Q'(1)` and the steps `Q̃_j(1) = L² Q(1)` multiply the
  constants by `L²` (`levelGaugeAverage_one_constL2`, `levelStep_one_constForm1L2`): `Q'(1)` is
  the plain mean over a block (Core `eq:block-average`), and `Q(1) = Q_st(1)` reproduces the
  constant `1`-forms (Core `prop:relative-average`(v)); so their composites over `j` levels
  multiply the constants by `L^{2j}`.

## Main definitions

* `CoreLean.GaugeGroup.LieSpace.constL2`: the constant `𝔤`-valued `ℓ²` functions.
* `CoreLean.GaugeGroup.LieSpace.constForm1L2`: the constant `𝔤`-valued `ℓ²` `1`-forms.

## Main statements

* `CoreLean.WilsonLoop.invariants_siteTranslationRep_id`,
  `CoreLean.WilsonLoop.invariants_bondTranslationRep_id`: the fields fixed by all the
  translations of the torus are the constants.
* `CoreLean.WilsonLoop.ker_covariantDerivative_one`: `ker D(1)` is the constants.
* `CoreLean.WilsonLoop.adjoint_covariantDerivative_one_constForm1L2`: `D(1)ᵀ c = 0` for a
  constant `1`-form `c`.
* `CoreLean.WilsonLoop.seqComp_levelGaugeAverage_one_constL2`,
  `CoreLean.WilsonLoop.seqComp_levelStep_one_constForm1L2`: `P_j(1)` and `Q_j(1)` are `L^{2j}`
  on the constants.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-eq:linear-setting`.
* Core `eq:block-average`, `prop:relative-average`(v), `def:operators`.
-/

@[expose] public section

open LinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace GaugeGroup.LieSpace

variable {G : GaugeGroup N} (hG : G.LieInput) (ι : Type*) (n : ℕ)

/-- **The constant `𝔤`-valued `ℓ²` functions**: `X ↦ (i ↦ X)`. -/
def constL2 : LieSpace hG →ₗ[ℝ] L2 hG ι :=
  (WithLp.linearEquiv 2 ℝ (ι → LieSpace hG)).symm.toLinearMap ∘ₗ LinearMap.pi fun _ ↦ .id

/-- **The constant `𝔤`-valued `ℓ²` `1`-forms**: `c ↦ ((μ, x) ↦ c μ)`. -/
def constForm1L2 : (Fin 4 → LieSpace hG) →ₗ[ℝ] L2 hG (Fin 4 × Site n) :=
  (WithLp.linearEquiv 2 ℝ (Fin 4 × Site n → LieSpace hG)).symm.toLinearMap ∘ₗ
    LinearMap.funLeft ℝ (LieSpace hG) Prod.fst

variable {hG ι n}

@[simp]
theorem ofLp_constL2_apply (X : LieSpace hG) (i : ι) : (constL2 hG ι X).ofLp i = X :=
  rfl

@[simp]
theorem ofLp_constForm1L2_apply (c : Fin 4 → LieSpace hG) (b : Fin 4 × Site n) :
    (constForm1L2 hG n c).ofLp b = c b.1 :=
  rfl

theorem valL2_constL2 (X : LieSpace hG) : valL2 hG ι (constL2 hG ι X) = fun _ ↦ val X :=
  rfl

theorem valForm1L2_constForm1L2 (c : Fin 4 → LieSpace hG) :
    valForm1L2 hG n (constForm1L2 hG n c) = fun μ _ ↦ val (c μ) :=
  rfl

theorem injective_constL2 [Nonempty ι] : Function.Injective (constL2 hG ι) := fun X Y h ↦ by
  simpa using congrArg (fun f : L2 hG ι ↦ f.ofLp (Classical.arbitrary ι)) h

theorem injective_constForm1L2 : Function.Injective (constForm1L2 hG n) := fun c d h ↦
  funext fun μ ↦ by simpa using congrArg (fun f : L2 hG (Fin 4 × Site n) ↦ f.ofLp (μ, 0)) h

/-- **A compression which maps the constant `val X` to `r • val X` maps `constL2 X` to
`r • constL2 X`**. -/
theorem compressL2_constL2 {κ : Type*} {T : (ι → Mat) →ₗ[ℝ] (κ → Mat)} {r : ℝ}
    (X : LieSpace hG) (hT : T (fun _ ↦ val X) = r • fun _ ↦ val X) :
    compressL2 hG T (constL2 hG ι X) = r • constL2 hG κ X := by
  rw [compressL2_apply, valL2_constL2, hT, map_smul, ← valL2_constL2, projL2_valL2]

/-- **A compression which maps the constant `1`-form `val c` to `r • val c` maps
`constForm1L2 c` to `r • constForm1L2 c`**. -/
theorem compressForm1L2_constForm1L2 {n' : ℕ} {T : Form1 N n →ₗ[ℝ] Form1 N n'} {r : ℝ}
    (c : Fin 4 → LieSpace hG)
    (hT : T (fun μ _ ↦ val (c μ)) = r • (fun μ _ ↦ val (c μ) : Form1 N n')) :
    compressForm1L2 hG T (constForm1L2 hG n c) = r • constForm1L2 hG n' c := by
  rw [compressForm1L2, LinearMap.comp_apply, LinearMap.comp_apply, valForm1L2_constForm1L2, hT,
    map_smul, ← valForm1L2_constForm1L2 (n := n'), projForm1L2_valForm1L2]

end GaugeGroup.LieSpace

namespace WilsonLoop

open GaugeGroup SequenceOperators MultiscaleAverages
open scoped LieSpace

variable {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ}

/-! ### The constants are the invariant fields -/

/-- **The `0`-forms fixed by all the translations of the torus are the constants.** -/
theorem invariants_siteTranslationRep_id :
    (siteTranslationRep (AddMonoidHom.id (Site n)) hG).invariants =
      range (LieSpace.constL2 hG (Site n)) := by
  ext f
  refine ⟨fun hf ↦ ⟨f.ofLp 0, WithLp.ofLp_injective 2 <| funext fun x ↦ ?_⟩, ?_⟩
  · have := congrArg (fun f : LieSpace.L2 hG (Site n) ↦ f.ofLp 0) (hf (Multiplicative.ofAdd x))
    simpa using this.symm
  · rintro ⟨X, rfl⟩ g
    rfl

/-- **The `1`-forms fixed by all the translations of the torus are the constants.** -/
theorem invariants_bondTranslationRep_id :
    (bondTranslationRep (AddMonoidHom.id (Site n)) hG).invariants =
      range (LieSpace.constForm1L2 hG n) := by
  ext f
  refine ⟨fun hf ↦ ⟨fun μ ↦ f.ofLp (μ, 0), WithLp.ofLp_injective 2 <| funext fun b ↦ ?_⟩, ?_⟩
  · have := congrArg (fun f : LieSpace.L2 hG (Fin 4 × Site n) ↦ f.ofLp (b.1, 0))
      (hf (Multiplicative.ofAdd b.2))
    simpa using this.symm
  · rintro ⟨c, rfl⟩ g
    rfl

/-! ### The gradient -/

/-- **The gradient `D(1)` kills the constant `0`-forms**, at every spacing. -/
@[simp]
theorem covariantDerivative_one_constL2 (a : ℂ) (X : LieSpace hG) :
    covariantDerivative hG a (1 : Config N n) (LieSpace.constL2 hG (Site n) X) = 0 := by
  rw [covariantDerivative, LieSpace.compressForm01L2, LinearMap.comp_apply, LinearMap.comp_apply,
    LieSpace.valL2_constL2, LinearMap.restrictScalars_apply, D0L_one_const, map_zero]

/-- **The kernel of the gradient `D(1)` at a real spacing `a ≠ 0` is the constants** (Supplement
`S-sec:symbols`, "Cosets"; `ker_compressForm01L2_D0L_one_le_invariants`). -/
theorem ker_covariantDerivative_one [NeZero n] {a : ℝ} (ha : a ≠ 0) :
    ker (covariantDerivative hG (a : ℂ) (1 : Config N n)) = range (LieSpace.constL2 hG (Site n)) :=
  le_antisymm ((ker_compressForm01L2_D0L_one_le_invariants hG ha _).trans
      (invariants_siteTranslationRep_id hG).le)
    (by rintro _ ⟨X, rfl⟩; exact covariantDerivative_one_constL2 hG _ X)

/-- **The transpose of the gradient `D(1)` kills the constant `1`-forms**: `D(1)ᵀ` commutes with
the translations (`isIntertwiningMap_covariantDerivative`), so `v = D(1)ᵀ c` is a constant
`0`-form (`invariants_siteTranslationRep_id`), and `‖v‖² = ⟨c, D(1) v⟩ = 0`
(`covariantDerivative_one_constL2`). -/
theorem adjoint_covariantDerivative_one_constForm1L2 [NeZero n] (a : ℂ) (c : Fin 4 → LieSpace hG) :
    (covariantDerivative hG a (1 : Config N n)).adjoint (LieSpace.constForm1L2 hG n c) = 0 := by
  have hD := isIntertwiningMap_covariantDerivative (hG := hG) (a := a) (U := (1 : Config N n))
    (φ₀ := AddMonoidHom.id (Site n)) (MonoidHom.id _) fun _ ↦ rfl
  have hv := (hD.adjoint (isUnitary_siteTranslationRep.comp _)
    (isUnitary_bondTranslationRep.comp _)).map_mem_invariants
      (v := LieSpace.constForm1L2 hG n c) ((invariants_bondTranslationRep_id hG).ge ⟨c, rfl⟩)
  obtain ⟨X, hX⟩ := (invariants_siteTranslationRep_id hG).le hv
  have h0 : ⟪LieSpace.constL2 hG (Site n) X,
      (covariantDerivative hG a (1 : Config N n)).adjoint (LieSpace.constForm1L2 hG n c)⟫ = 0 := by
    rw [adjoint_inner_right, covariantDerivative_one_constL2, inner_zero_left]
  rw [← hX] at h0 ⊢
  exact inner_self_eq_zero.1 h0

/-! ### The averages -/

variable {h m k : ℕ} {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

/-- **The coarse gauge average of a level at `U = 1` is `L²` on the constants**: `Q'(1)`, the
plain mean over a block (Core `eq:block-average`), reproduces the constants (`QpStep_one_const`),
for a logarithm with `log 1 = 0`. -/
theorem levelGaugeAverage_one_constL2 (hlog : log 1 = 0) (j : ℕ) (X : LieSpace hG) :
    levelGaugeAverage hG h m k inN log 1 j (LieSpace.constL2 hG _ X) =
      ((2 * h + 1 : ℕ) : ℝ) ^ 2 • LieSpace.constL2 hG _ X := by
  rw [levelGaugeAverage, Mpow_one hlog]
  refine LieSpace.compressL2_constL2 X ?_
  rw [LinearMap.restrictScalars_apply, LinearMap.smul_apply, QpStep_one_const, ← Nat.cast_pow,
    ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

/-- **The composite `P_j(1)` of the coarse gauge averages is `L^{2j}` on the constants**
(`levelGaugeAverage_one_constL2`). -/
theorem seqComp_levelGaugeAverage_one_constL2 (hlog : log 1 = 0) (j : ℕ) (X : LieSpace hG) :
    seqComp (levelGaugeAverage hG h m k inN log 1) j (LieSpace.constL2 hG _ X) =
      ((2 * h + 1 : ℕ) : ℝ) ^ (2 * j) • LieSpace.constL2 hG _ X := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [seqComp_succ, LinearMap.comp_apply, ih, map_smul, levelGaugeAverage_one_constL2 hG hlog,
      smul_smul, ← pow_add, mul_add, mul_one, add_comm]

/-- **The step of a level at `U = 1` is `L²` on the constant `1`-forms** (Core
`prop:relative-average`(v): `Q(1)` reproduces the constant `1`-forms, `Qstep_one_const`), for a
logarithm with `log 1 = 0`. -/
theorem levelStep_one_constForm1L2 (hlog : log 1 = 0) (j : ℕ) (c : Fin 4 → LieSpace hG) :
    levelStep hG h m k inN log 1 j (LieSpace.constForm1L2 hG _ c) =
      ((2 * h + 1 : ℕ) : ℝ) ^ 2 • LieSpace.constForm1L2 hG _ c := by
  rw [levelStep, levelStepAt, Mpow_one hlog]
  refine LieSpace.compressForm1L2_constForm1L2 c ?_
  rw [LinearMap.restrictScalars_apply, LinearMap.smul_apply, Qstep_one_const, ← Nat.cast_pow,
    ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

/-- **The composite `Q_j(1)` of the steps is `L^{2j}` on the constant `1`-forms**
(`levelStep_one_constForm1L2`). -/
theorem seqComp_levelStep_one_constForm1L2 (hlog : log 1 = 0) (j : ℕ) (c : Fin 4 → LieSpace hG) :
    seqComp (levelStep hG h m k inN log 1) j (LieSpace.constForm1L2 hG _ c) =
      ((2 * h + 1 : ℕ) : ℝ) ^ (2 * j) • LieSpace.constForm1L2 hG _ c := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [seqComp_succ, LinearMap.comp_apply, ih, map_smul, levelStep_one_constForm1L2 hG hlog,
      smul_smul, ← pow_add, mul_add, mul_one, add_comm]

end WilsonLoop

end CoreLean
