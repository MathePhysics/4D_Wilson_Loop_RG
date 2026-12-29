module

public import CoreLean.WilsonLoop.Core.CompressedInverseConj
public import CoreLean.WilsonLoop.Core.SequenceOperatorsCast
public import CoreLean.WilsonLoop.Core.SeqDomDilation

/-!
# The operators of a sequence under a dilation — covariance of `Q`, `Q^*`, `G'`, `R`, `Δ_𝖺`, `G`

If `S'` is the sequence `S` in other units (`CoreLean.Lattices.SeqDom.IsDilation`, every length
multiplied by `λ = S.dilationFactor S'`), the operators of `def:operators` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) on `S'`, at the transported configuration, are the
conjugates of those on `S` by the transports of the index sets, times `λ^δ` with `δ` the physical
dimension of the operator:

| operator | upstream | degree |
|---|---|---|
| averages `Q`, `Q'` and transposes `Q^*`, `Q'^*` | `Qseq`, `Qpseq`, `QseqStar`, `QpseqStar` | `0` |
| constraint operators `Q^*𝖺Q`, `Q'^*𝖺Q'` | `constraintOp`, `constraintOp0` | `-2` |
| `Δ'_𝖺 = Δ_U + Q'^*𝖺Q'`, `Δ_𝖺 = Δ(U) + DRD^* + Q^*𝖺Q` | `DeltaP`, `DeltaA` | `-2` |
| `G' = (Δ'_𝖺)⁻¹`, `G = (Δ_𝖺)⁻¹` | `Gp`, `Gs` | `2` |
| `P`, `R = I - P` | `Ps`, `Rs` | `0` |

This is the covariance of the operators of a sequence under the change of units of [WL] (the proof
of `lem:infinite-volume`), the second half of the dilation covariance after the homogeneity in the
spacing on a fixed lattice (`Lattice/SpacingHomogeneity.lean`).

## Main definitions

* `IsDilation.lbondFunEquiv`, `IsDilation.bptFunEquiv`: the transports of the functions on the
  bonds of the layers and on the points of `𝐁` along the dilation.

## Main statements

* `IsDilation.Qseq_eq`, `Qpseq_eq`: `Q_{S'}(U') = f Q_S(U) e⁻¹` with `e` the transport of the forms
  of `T^{(0)}` and `f` that of the functions on the bonds (on `𝐁`).
* `IsDilation.pairForm1_eq`, `pairForm0_eq`, `pairLB_eq`, `pairB_eq`: the pairings are multiplied
  by `λ⁴`; hence `IsDilation.QseqStar_eq`, `QpseqStar_eq` (degree `0`).
* `IsDilation.constraintOp_eq`, `constraintOp0_eq`, `DeltaP_eq`, `Gp_eq`, `Ps_eq`, `Rs_eq`,
  `DeltaA_eq`, `Gs_eq`: the degrees of the table.
* `IsDilation.cinv_piF0_eq_of_eq`, `cinv_piF1_eq_of_eq`, `Hop_eq_of_eq`: the compressed inverse of
  an operator of degree `-2` is of degree `2`, and `H = GQ^*(QGQ^*)⁻¹` of an operator of degree `2`
  is of degree `0` (the steps of `G'`, `G`, `G_π`, `G_1`, `H`, `H_1`).

## Implementation notes

* The fine lattices of `S` and `S'` have sizes equal only propositionally (`IsDilation.N0_eq`); the
  forms are transported by `Form0.castₗ`, `Form1.castₗ`, the domain `Ω_D` by its image under
  `Site.cast`.  The operators are compared as linear maps, with `LinearEquiv.conj` and
  `LinearEquiv.arrowCongr`; every statement is then a rewriting with the conjugation API of
  `Core/CompressedInverseConj.lean`.
* The degrees are written with the complex factor `(S.dilationFactor S' : ℂ)`, nonzero
  (`SeqDom.ofReal_dilationFactor_ne_zero`).

## References

* Core `def:operators`, `def:dirichlet-domain`(i), `eq:constraint-forms`, `def:hessian`.
* [WL] proof of `lem:infinite-volume` (the change of units); ledger rows 430, 1020, 1260.
-/

@[expose] public section

open LinearMap (BilinForm)

noncomputable section

namespace CoreLean

open Lattices SequenceIndex MultiscaleAverages ConcretePairing SequenceAverages SequenceOperators
  CompressedInverse

namespace Lattices.SeqDom.IsDilation

variable {N : ℕ} {S S' : SeqDom} (h : S.IsDilation S')

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The transports of the index sets -/

/-- **The transport of the functions on the bonds of the layers** along a dilation,
`f ↦ f ∘ (λ ·)⁻¹`. -/
def lbondFunEquiv (M : Type*) [AddCommMonoid M] [Module ℂ M] :
    (LBond S → M) ≃ₗ[ℂ] (LBond S' → M) :=
  LinearEquiv.funCongrLeft ℂ M h.lbondEquiv.symm

@[simp]
theorem lbondFunEquiv_apply {M : Type*} [AddCommMonoid M] [Module ℂ M] (f : LBond S → M)
    (c : LBond S') : h.lbondFunEquiv M f c = f (h.lbondEquiv.symm c) :=
  rfl

@[simp]
theorem lbondFunEquiv_symm_apply {M : Type*} [AddCommMonoid M] [Module ℂ M] (f : LBond S' → M)
    (c : LBond S) : (h.lbondFunEquiv M).symm f c = f (h.lbondEquiv c) :=
  rfl

/-- **The transport of the functions on the points of `𝐁`** along a dilation. -/
def bptFunEquiv (M : Type*) [AddCommMonoid M] [Module ℂ M] :
    (BPt S → M) ≃ₗ[ℂ] (BPt S' → M) :=
  LinearEquiv.funCongrLeft ℂ M h.bptEquiv.symm

@[simp]
theorem bptFunEquiv_apply {M : Type*} [AddCommMonoid M] [Module ℂ M] (f : BPt S → M)
    (y : BPt S') : h.bptFunEquiv M f y = f (h.bptEquiv.symm y) :=
  rfl

@[simp]
theorem bptFunEquiv_symm_apply {M : Type*} [AddCommMonoid M] [Module ℂ M] (f : BPt S' → M)
    (y : BPt S) : (h.bptFunEquiv M).symm f y = f (h.bptEquiv y) :=
  rfl

/-! ### The factor and the pairings -/

include h

/-- The fine spacing `a₀`, as a complex number, is multiplied by the factor. -/
theorem a0C_eq : ((a0 S' : ℝ) : ℂ) = (S.dilationFactor S' : ℂ) * ((a0 S : ℝ) : ℂ) := by
  rw [h.a0_eq, Complex.ofReal_mul]

/-- **The pairing of the `1`-forms of `T^{(0)}` is multiplied by `λ⁴`.** -/
theorem pairForm1_eq :
    pairForm1 (N := N) ((a0 S' : ℝ) : ℂ) =
      (S.dilationFactor S' : ℂ) ^ 4 •
        BilinForm.congr (Form1.castₗ h.N0_eq) (pairForm1 ((a0 S : ℝ) : ℂ)) := by
  rw [h.a0C_eq, pairForm1_mul_spacing, pairForm1_cast]

/-- **The pairing of the `0`-forms of `T^{(0)}` is multiplied by `λ⁴`.** -/
theorem pairForm0_eq :
    pairForm0 (N := N) ((a0 S' : ℝ) : ℂ) =
      (S.dilationFactor S' : ℂ) ^ 4 •
        BilinForm.congr (Form0.castₗ h.N0_eq) (pairForm0 ((a0 S : ℝ) : ℂ)) := by
  rw [h.a0C_eq, pairForm0_mul_spacing, pairForm0_cast]

/-- **The pairing `Σ_c a_c⁴ tr μ(c)ν(c)` of the functions on the bonds is multiplied by `λ⁴`.** -/
theorem pairLB_eq :
    pairLB S' N =
      (S.dilationFactor S' : ℂ) ^ 4 • BilinForm.congr (h.lbondFunEquiv _) (pairLB S N) := by
  refine LinearMap.ext₂ fun f g ↦ ?_
  have e := h.pairLB_comp_symm (f ∘ h.lbondEquiv) (g ∘ h.lbondEquiv)
  simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at e
  rw [e, LinearMap.smul_apply, LinearMap.smul_apply, BilinForm.congr_apply, smul_eq_mul,
    Complex.ofReal_pow]
  rfl

/-- **The pairing `Σ_y a_y⁴ tr μ(y)ν(y)` of the functions on `𝐁` is multiplied by `λ⁴`.** -/
theorem pairB_eq :
    pairB S' N =
      (S.dilationFactor S' : ℂ) ^ 4 • BilinForm.congr (h.bptFunEquiv _) (pairB S N) := by
  refine LinearMap.ext₂ fun f g ↦ ?_
  have e := h.pairB_comp_symm (f ∘ h.bptEquiv) (g ∘ h.bptEquiv)
  simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at e
  rw [e, LinearMap.smul_apply, LinearMap.smul_apply, BilinForm.congr_apply, smul_eq_mul,
    Complex.ofReal_pow]
  rfl

/-! ### The averages and their transposes -/

/-- The average `Q` of the transported configuration and `1`-form, at the transported bond, is the
average at the bond. -/
theorem Qseq_cast_apply (inN : GLN → Prop) (log : GLN → Mat) (U : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) (c : LBond S) :
    Qseq S' inN log (U.cast h.N0_eq) (Form1.cast h.N0_eq A) (h.lbondEquiv c) =
      Qseq S inN log U A c := by
  have hc := h.crd_lbondEquiv c
  simp only [LBond.scale] at hc
  rw [Qseq_apply, Qseq_apply, hc]
  change Qcomp (hS S') S'.mT S'.k inN log (U.cast h.N0_eq) c.1.1 (Form1.cast h.N0_eq A) c.1.2.2 _ =
    _
  rw [Qcomp_cast h.hS_eq.symm h.mT_add_k.symm inN log U c.2.1 (h.lbondEquiv c).2.1]
  simp only [LinearEquiv.arrowCongr_apply, Form1.castₗ_symm, Form1.castₗ_apply, Form1.cast_cast,
    Form1.cast_rfl, Form1.cast_apply_cast]

/-- **The average `Q` of `def:operators`(i) is covariant under a dilation (degree `0`)**:
`Q_{S'}(U') = f Q_S(U) e⁻¹`, `e` the transport of the `1`-forms of `T^{(0)}`, `f` that of the
functions on the bonds of the layers. -/
theorem Qseq_eq (inN : GLN → Prop) (log : GLN → Mat) (U : Config N (SequenceAverages.N0 S)) :
    Qseq S' inN log (U.cast h.N0_eq) =
      (Form1.castₗ h.N0_eq).arrowCongr (h.lbondFunEquiv _) (Qseq S inN log U) := by
  refine LinearMap.ext fun A' ↦ funext fun c' ↦ ?_
  obtain ⟨A, rfl⟩ := (Form1.castₗ (N := N) h.N0_eq).surjective A'
  obtain ⟨c, rfl⟩ := h.lbondEquiv.surjective c'
  simpa only [Form1.castₗ_apply, LinearEquiv.arrowCongr_apply, Form1.castₗ_symm, Form1.cast_cast,
    Form1.cast_rfl, lbondFunEquiv_apply, lbondEquiv_symm, symm_lbondEquiv_lbondEquiv] using
    h.Qseq_cast_apply inN log U A c

/-- The average `Q'` of the transported configuration and `0`-form, at the transported point, is
the average at the point. -/
theorem Qpseq_cast_apply (inN : GLN → Prop) (log : GLN → Mat) (U : Config N (SequenceAverages.N0 S))
    (l : Form0 N (SequenceAverages.N0 S)) (y : BPt S) :
    Qpseq S' inN log (U.cast h.N0_eq) (Form0.castₗ h.N0_eq l) (h.bptEquiv y) =
      Qpseq S inN log U l y := by
  have hy := h.crd_bptEquiv y
  rw [Qpseq_apply, Qpseq_apply, hy]
  change Qpcomp (hS S') S'.mT S'.k inN log (U.cast h.N0_eq) y.1.1 (Form0.castₗ h.N0_eq l) _ = _
  rw [Qpcomp_cast h.hS_eq.symm h.mT_add_k.symm inN log U y.2.1 (h.bptEquiv y).2.1]
  simp only [LinearEquiv.arrowCongr_apply, Form0.castₗ_symm, Form0.castₗ_castₗ, Form0.castₗ_rfl,
    LinearEquiv.refl_apply, Form0.castₗ_apply_cast]

/-- **The average `Q'` of `0`-forms of `def:operators`(i) is covariant under a dilation (degree
`0`).** -/
theorem Qpseq_eq (inN : GLN → Prop) (log : GLN → Mat) (U : Config N (SequenceAverages.N0 S)) :
    Qpseq S' inN log (U.cast h.N0_eq) =
      (Form0.castₗ h.N0_eq).arrowCongr (h.bptFunEquiv _) (Qpseq S inN log U) := by
  refine LinearMap.ext fun l' ↦ funext fun y' ↦ ?_
  obtain ⟨l, rfl⟩ := (Form0.castₗ (N := N) h.N0_eq).surjective l'
  obtain ⟨y, rfl⟩ := h.bptEquiv.surjective y'
  simpa only [LinearEquiv.arrowCongr_apply, Form0.castₗ_symm, Form0.castₗ_castₗ, Form0.castₗ_rfl,
    LinearEquiv.refl_apply, bptFunEquiv_apply, bptEquiv_symm, symm_bptEquiv_bptEquiv] using
    h.Qpseq_cast_apply inN log U l y

/-- **The transpose `Q^*` (`def:operators`(iii)) is covariant under a dilation (degree `0`)**: both
pairings are multiplied by `λ⁴`. -/
theorem QseqStar_eq (inN : GLN → Prop) (log : GLN → Mat) (U : Config N (SequenceAverages.N0 S)) :
    QseqStar S' inN log (U.cast h.N0_eq) =
      (h.lbondFunEquiv _).arrowCongr (Form1.castₗ h.N0_eq) (QseqStar S inN log U) := by
  rw [QseqStar, QseqStar, h.Qseq_eq, transpose_eq_smul_arrowCongr _ _ _ _
    (pairForm1_nondegenerate (a0_pos S)) _ h.pairForm1_eq h.pairLB_eq,
    inv_mul_cancel₀ (pow_ne_zero 4 (S.ofReal_dilationFactor_ne_zero S')), one_smul]

/-- **The transpose `Q'^*` (`def:operators`(iii)) is covariant under a dilation (degree `0`).** -/
theorem QpseqStar_eq (inN : GLN → Prop) (log : GLN → Mat) (U : Config N (SequenceAverages.N0 S)) :
    QpseqStar S' inN log (U.cast h.N0_eq) =
      (h.bptFunEquiv _).arrowCongr (Form0.castₗ h.N0_eq) (QpseqStar S inN log U) := by
  rw [QpseqStar, QpseqStar, h.Qpseq_eq, transpose_eq_smul_arrowCongr _ _ _ _
    (pairForm0_nondegenerate (a0_pos S)) _ h.pairForm0_eq h.pairB_eq,
    inv_mul_cancel₀ (pow_ne_zero 4 (S.ofReal_dilationFactor_ne_zero S')), one_smul]

/-! ### The constraint operators -/

/-- The weights `𝖺 a_c⁻²` of the constraint form on the bonds are multiplied by `λ⁻²`. -/
theorem constraintWeight_lbond (aa : ℂ) :
    mulW (N := N) (fun c : LBond S' ↦ aa * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) =
      ((S.dilationFactor S' : ℂ) ^ 2)⁻¹ •
        (h.lbondFunEquiv _).conj (mulW fun c : LBond S ↦ aa * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) := by
  rw [lbondFunEquiv, ← mulW_comp, ← mulW_smul]
  congr 1
  funext c'
  obtain ⟨c, rfl⟩ := h.lbondEquiv.surjective c'
  simp only [ac_lbondEquiv, Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply,
    smul_eq_mul, Complex.ofReal_mul]
  ring

/-- The weights `𝖺_{j(y)} a_y⁻²` of the constraint form on `𝐁` are multiplied by `λ⁻²`. -/
theorem constraintWeight_bpt (aa : ℝ) :
    mulW (N := N) (fun y : BPt S' ↦ ((aseq aa S'.L y.1.1 : ℝ) : ℂ) * (((y.ay : ℝ) : ℂ) ^ 2)⁻¹) =
      ((S.dilationFactor S' : ℂ) ^ 2)⁻¹ • (h.bptFunEquiv _).conj
        (mulW fun y : BPt S ↦ ((aseq aa S.L y.1.1 : ℝ) : ℂ) * (((y.ay : ℝ) : ℂ) ^ 2)⁻¹) := by
  rw [bptFunEquiv, ← mulW_comp, ← mulW_smul]
  congr 1
  funext y'
  obtain ⟨y, rfl⟩ := h.bptEquiv.surjective y'
  simp only [ay_bptEquiv, Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply,
    smul_eq_mul, Complex.ofReal_mul, h.L_eq, bptEquiv_val]
  ring

/-- **The constraint operator `Q^*𝖺Q` (`eq:constraint-forms`) is of degree `-2` under a
dilation.** -/
theorem constraintOp_eq (inN : GLN → Prop) (log : GLN → Mat) (U : Config N (SequenceAverages.N0 S))
    (aa : ℂ) :
    constraintOp S' inN log (U.cast h.N0_eq) aa =
      ((S.dilationFactor S' : ℂ) ^ 2)⁻¹ •
        (Form1.castₗ h.N0_eq).conj (constraintOp S inN log U aa) := by
  rw [constraintOp, constraintOp, h.QseqStar_eq, h.Qseq_eq, h.constraintWeight_lbond]
  refine LinearMap.ext fun A ↦ ?_
  simp only [LinearMap.coe_comp, LinearMap.coe_smul, Function.comp_apply,
    LinearEquiv.arrowCongr_apply, Form1.castₗ_symm, Form1.castₗ_apply, Pi.smul_apply,
    LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, map_smul, LinearMap.smul_apply]

/-- **The constraint operator `Q'^*𝖺Q'` (`eq:constraint-forms`) is of degree `-2` under a
dilation.** -/
theorem constraintOp0_eq (inN : GLN → Prop) (log : GLN → Mat)
    (U : Config N (SequenceAverages.N0 S)) (aa : ℝ) :
    constraintOp0 S' inN log (U.cast h.N0_eq) aa =
      ((S.dilationFactor S' : ℂ) ^ 2)⁻¹ •
        (Form0.castₗ h.N0_eq).conj (constraintOp0 S inN log U aa) := by
  rw [constraintOp0, constraintOp0, h.QpseqStar_eq, h.Qpseq_eq, h.constraintWeight_bpt]
  refine LinearMap.ext fun l ↦ ?_
  simp only [LinearMap.coe_comp, LinearMap.coe_smul, Function.comp_apply,
    LinearEquiv.arrowCongr_apply, Form0.castₗ_symm, Pi.smul_apply, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply, map_smul, LinearMap.smul_apply]

/-! ### The operators of a sequence -/

/-- The compression `π` of the functions on the bonds is invariant under the dilation. -/
theorem piFun_lbond {G : GaugeGroup N} (hG : G.LieInput) :
    (h.lbondFunEquiv _).conj (piFun hG (LBond S)) = piFun hG (LBond S') :=
  piFun_conj_funCongrLeft _ hG

/-- The compression `π` of the functions on `𝐁` is invariant under the dilation. -/
theorem piFun_bpt {G : GaugeGroup N} (hG : G.LieInput) :
    (h.bptFunEquiv _).conj (piFun hG (BPt S)) = piFun hG (BPt S') :=
  piFun_conj_funCongrLeft _ hG

/-- **The compressed inverse on the `0`-forms of the transported domain** of an operator of degree
`-2` under a dilation is of degree `2`. -/
theorem cinv_piF0_eq_of_eq [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Site (SequenceAverages.N0 S))) {T : Module.End ℂ (Form0 N (SequenceAverages.N0 S))}
    {T' : Module.End ℂ (Form0 N (SequenceAverages.N0 S'))}
    (hT : T' = ((S.dilationFactor S' : ℂ) ^ 2)⁻¹ • (Form0.castₗ h.N0_eq).conj T) :
    cinv (piF0 hG (Site.cast h.N0_eq '' ΩD)) T' =
      (S.dilationFactor S' : ℂ) ^ 2 • (Form0.castₗ h.N0_eq).conj (cinv (piF0 hG ΩD) T) := by
  rw [hT, piF0_cast, cinv_conj_smul _ (piF0_idem hG ΩD) _
    (inv_ne_zero (S.ofReal_dilationFactor_sq_ne_zero S')), inv_inv]

/-- **The compressed inverse on the `1`-forms of the transported domain** of an operator of degree
`-2` under a dilation is of degree `2`. -/
theorem cinv_piF1_eq_of_eq [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Site (SequenceAverages.N0 S))) {T : Module.End ℂ (Form1 N (SequenceAverages.N0 S))}
    {T' : Module.End ℂ (Form1 N (SequenceAverages.N0 S'))}
    (hT : T' = ((S.dilationFactor S' : ℂ) ^ 2)⁻¹ • (Form1.castₗ h.N0_eq).conj T) :
    cinv (piF1 hG (Site.cast h.N0_eq '' ΩD)) T' =
      (S.dilationFactor S' : ℂ) ^ 2 • (Form1.castₗ h.N0_eq).conj (cinv (piF1 hG ΩD) T) := by
  rw [hT, piF1_cast, cinv_conj_smul _ (piF1_idem hG ΩD) _
    (inv_ne_zero (S.ofReal_dilationFactor_sq_ne_zero S')), inv_inv]

/-- **`H = GQ^*(QGQ^*)⁻¹` for an operator `G` of degree `2` under a dilation is of degree `0`**:
the averages `Q`, `Q^*` of the dilated configuration are conjugate to those of `S`
(`Qseq_eq`, `QseqStar_eq`) and `H` does not change when `G` is scaled (`Hop_smul_G`). -/
theorem Hop_eq_of_eq [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (inN : GLN → Prop)
    (log : GLN → Mat) (U : Config N (SequenceAverages.N0 S))
    {T : Module.End ℂ (Form1 N (SequenceAverages.N0 S))}
    {T' : Module.End ℂ (Form1 N (SequenceAverages.N0 S'))}
    (hT : T' = (S.dilationFactor S' : ℂ) ^ 2 • (Form1.castₗ h.N0_eq).conj T) :
    Hop (piFun hG (LBond S')) T' (Qseq S' inN log (U.cast h.N0_eq))
        (QseqStar S' inN log (U.cast h.N0_eq)) =
      (h.lbondFunEquiv _).arrowCongr (Form1.castₗ h.N0_eq)
        (Hop (piFun hG (LBond S)) T (Qseq S inN log U) (QseqStar S inN log U)) := by
  rw [hT, h.Qseq_eq, h.QseqStar_eq, ← h.piFun_lbond hG,
    Hop_smul_G (conj_idem _ (piFun_idem hG _)) (S.ofReal_dilationFactor_sq_ne_zero S'), Hop_conj]

/-- **`Δ'_𝖺 = Δ_U + Q'^*𝖺Q'` is of degree `-2` under a dilation.** -/
theorem DeltaP_eq (inN : GLN → Prop) (log : GLN → Mat) (U : Config N (SequenceAverages.N0 S))
    (aa : ℝ) :
    DeltaP S' inN log (U.cast h.N0_eq) aa =
      ((S.dilationFactor S' : ℂ) ^ 2)⁻¹ • (Form0.castₗ h.N0_eq).conj (DeltaP S inN log U aa) := by
  rw [DeltaP, DeltaP, h.a0C_eq, Ds1L_mul_spacing, D0L_mul_spacing, Ds1L_cast, D0L_cast,
    h.constraintOp0_eq]
  refine LinearMap.ext fun l ↦ ?_
  simp [smul_smul, sq]

/-- **`G' = (Δ'_𝖺)⁻¹` is of degree `2` under a dilation**, the domain `Ω_D` transported. -/
theorem Gp_eq [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (inN : GLN → Prop)
    (log : GLN → Mat) (U : Config N (SequenceAverages.N0 S)) (aa : ℝ)
    (ΩD : Set (Site (SequenceAverages.N0 S))) :
    Gp S' hG inN log (U.cast h.N0_eq) aa (Site.cast h.N0_eq '' ΩD) =
      (S.dilationFactor S' : ℂ) ^ 2 • (Form0.castₗ h.N0_eq).conj (Gp S hG inN log U aa ΩD) := by
  rw [Gp, Gp]
  exact h.cinv_piF0_eq_of_eq hG ΩD (h.DeltaP_eq inN log U aa)

/-- **`P = G'Q'^*(Q'G'²Q'^*)⁻¹Q'G'` is of degree `0` under a dilation.** -/
theorem Ps_eq [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (inN : GLN → Prop)
    (log : GLN → Mat) (U : Config N (SequenceAverages.N0 S)) (aa : ℝ)
    (ΩD : Set (Site (SequenceAverages.N0 S))) :
    Ps S' hG inN log (U.cast h.N0_eq) aa (Site.cast h.N0_eq '' ΩD) =
      (Form0.castₗ h.N0_eq).conj (Ps S hG inN log U aa ΩD) := by
  rw [Ps, Ps, h.Gp_eq, h.Qpseq_eq, h.QpseqStar_eq, ← h.piFun_bpt hG,
    Xop_smul_Gp (conj_idem _ (piFun_idem hG _))
      (S.ofReal_dilationFactor_sq_ne_zero S'), Xop_conj]

/-- **`R = I - P` is of degree `0` under a dilation.** -/
theorem Rs_eq [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (inN : GLN → Prop)
    (log : GLN → Mat) (U : Config N (SequenceAverages.N0 S)) (aa : ℝ)
    (ΩD : Set (Site (SequenceAverages.N0 S))) :
    Rs S' hG inN log (U.cast h.N0_eq) aa (Site.cast h.N0_eq '' ΩD) =
      (Form0.castₗ h.N0_eq).conj (Rs S hG inN log U aa ΩD) := by
  rw [Rs, Rs, h.Gp_eq, h.Qpseq_eq, h.QpseqStar_eq, ← h.piFun_bpt hG, piF0_cast,
    Rop_smul_Gp (conj_idem _ (piFun_idem hG _))
      (S.ofReal_dilationFactor_sq_ne_zero S'), Rop_conj]

/-- **`Δ_𝖺 = Δ(U) + DRD^* + Q^*𝖺Q` is of degree `-2` under a dilation.** -/
theorem DeltaA_eq [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (inN : GLN → Prop)
    (log : GLN → Mat) (U : Config N (SequenceAverages.N0 S)) (aa : ℝ)
    (ΩD : Set (Site (SequenceAverages.N0 S))) (ha : ((a0 S : ℝ) : ℂ) ≠ 0)
    (ha' : ((a0 S' : ℝ) : ℂ) ≠ 0) :
    DeltaA S' hG inN log (U.cast h.N0_eq) aa (Site.cast h.N0_eq '' ΩD) ha' =
      ((S.dilationFactor S' : ℂ) ^ 2)⁻¹ •
        (Form1.castₗ h.N0_eq).conj (DeltaA S hG inN log U aa ΩD ha) := by
  have hca : (S.dilationFactor S' : ℂ) * ((a0 S : ℝ) : ℂ) ≠ 0 := h.a0C_eq ▸ ha'
  have hH : hessLin ((a0 S' : ℝ) : ℂ) hG ha' (U.cast h.N0_eq) =
      hessLin ((S.dilationFactor S' : ℂ) * ((a0 S : ℝ) : ℂ)) hG hca (U.cast h.N0_eq) := by
    simp only [h.a0C_eq]
  rw [DeltaA, DeltaA, hH, hessLin_mul_spacing _ _ hG _ hca ha, hessLin_cast, h.Rs_eq,
    h.constraintOp_eq, h.a0C_eq, Ds1L_mul_spacing, D0L_mul_spacing, Ds1L_cast, D0L_cast]
  refine LinearMap.ext fun A ↦ ?_
  simp [smul_smul, sq]

/-- **`G = (Δ_𝖺)⁻¹` is of degree `2` under a dilation.** -/
theorem Gs_eq [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (inN : GLN → Prop)
    (log : GLN → Mat) (U : Config N (SequenceAverages.N0 S)) (aa : ℝ)
    (ΩD : Set (Site (SequenceAverages.N0 S))) (ha : ((a0 S : ℝ) : ℂ) ≠ 0)
    (ha' : ((a0 S' : ℝ) : ℂ) ≠ 0) :
    Gs S' hG inN log (U.cast h.N0_eq) aa (Site.cast h.N0_eq '' ΩD) ha' =
      (S.dilationFactor S' : ℂ) ^ 2 • (Form1.castₗ h.N0_eq).conj (Gs S hG inN log U aa ΩD ha) := by
  rw [Gs, Gs]
  exact h.cinv_piF1_eq_of_eq hG ΩD (h.DeltaA_eq hG inN log U aa ΩD ha ha')

end Lattices.SeqDom.IsDilation

end CoreLean
