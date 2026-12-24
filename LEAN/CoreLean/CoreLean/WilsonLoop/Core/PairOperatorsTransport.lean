module

public import CoreLean.UnitLatticeIVLandau
public import CoreLean.WilsonLoop.Core.CompressedInverseConj
public import CoreLean.WilsonLoop.Core.PairConcreteBridge

@[expose] public section

/-!
# The operators of a pair along linear equivalences: `def:landau-operators` transported

The operators of a pair of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:landau-operators`) are built from the configuration `U` and the current `J` of the pair by
the covariant derivatives `D`, `D^*`, the Hessian `Δ(U)`, the averages `Q'`, `Q` and the part
`𝖢^{(2)}` of the second order of the remainder, the compressions `π`, the pairings, compositions,
compressed inverses and symmetric operators of bilinear forms.  Hence, if four linear
equivalences `e₀`, `e₁`, `e_𝐁`, `e_L` of the `0`-forms, the `1`-forms, the functions on `𝐁` and the
functions on the bonds of the layers preserve the pairings and intertwine these inputs at two pairs
`d` and `d'` (`PairConcrete.Data.Transport`), they intertwine every operator of
`def:landau-operators` at `d` and `d'`: `G'`, `R`, `λ`, `Δ'_π`, `G_π`, `H`, `Δ^{(2)}`, `𝒫`, `𝒫^T`,
`Δ^{(2)}_π`, `G_1`, `H_1`, `(Q G_1 Q^*)^{-1}` and `(Q G_1 Q^*)^{-1} - 𝖺`.

This is the algebra of the proof of `thm:unit-lattice`(iv): "the operators at the transformed pair
are the conjugates of those at the pair".  The covariance of the inputs is the analytic part, which
depends on the transformation: a gauge transformation (`Core/PairOperatorsCovariance.lean`) or an
isometry of the sequence (`Core/SignedPermPairTransport.lean`).

## Main definitions

* `CoreLean.PairConcrete.Data.AveragesTransport d d' e₀ e₁ e_𝐁 e_L`: `Q'`, `Q` and `𝖢^{(2)}` at
  `d'` are the conjugates of those at `d`.
* `CoreLean.PairConcrete.Data.Transport hG d d' e₀ e₁ e_𝐁 e_L`: the same for every input of the
  operators of `def:landau-operators`, with the pairings preserved.

## Main statements

* `CoreLean.ConcretePairing.transpose_arrowCongr_of_isometry`: the transpose of a conjugate along
  isometries of the pairings is the conjugate of the transpose.
* `CoreLean.CompressedInverse.cinv_conj_of_compress`: the compressed inverse of an operator whose
  compression is a conjugate is the conjugate.
* `CoreLean.PairConcrete.Data.Transport.G1_eq`, `H1_eq`, `blockFormInverse_eq`,
  `blockOperator_eq`: `G_1`, `H_1`, `(Q G_1 Q^*)^{-1}` and `(Q G_1 Q^*)^{-1} - 𝖺` at `d'` are the
  conjugates of those at `d`.

## Implementation notes

* **Compressed inputs.**  The Hessian enters `G_π` and `G_1` only through its compression
  `π Δ(U) π` (`cinv_compress`), and only the compression is covariant under the symmetries of the
  lattice (upstream's `SignedPerm.hessOp_compress_config`);
  the field `Data.Transport.hess_map` asks for the compression only.  Likewise `Δ'_π` is the
  symmetric operator of `⟨X(A, B), J⟩`, which depends only on the symmetrisation of the gauge
  defect, and only the symmetrised `𝒟₃` is covariant under a reflection (upstream's
  `SignedPerm.defect3s_config`).
* **Pointwise and conjugated forms.**  The fields and the intermediate statements are pointwise,
  `T' (e x) = e' (T x)`; the compressed inverses are compared through the conjugation API of
  `Core/CompressedInverseConj.lean`, and the final statements are conjugations
  (`LinearEquiv.conj`, `LinearEquiv.arrowCongr`), the form of their consumers.

## References

* Core, `def:landau-operators`, `def:operators`, `thm:propagators`(iii), `def:grid-maps`(iii), the
  proof of `thm:unit-lattice`(iv).
-/

open LinearMap (BilinForm)

noncomputable section

namespace CoreLean

/-! ### Linear equivalences intertwining two maps -/

section Intertwine

variable {R V V' W W' : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid V'] [Module R V'] [AddCommMonoid W] [Module R W] [AddCommMonoid W'] [Module R W']

/-- A map is the conjugate `f T e⁻¹` iff it intertwines `T` along `e` and `f`. -/
theorem _root_.LinearEquiv.eq_arrowCongr_iff (e : V ≃ₗ[R] V') (f : W ≃ₗ[R] W')
    {T : V →ₗ[R] W} {T' : V' →ₗ[R] W'} : T' = e.arrowCongr f T ↔ ∀ x, T' (e x) = f (T x) := by
  refine ⟨fun h x ↦ by simp [h], fun h ↦ LinearMap.ext fun x ↦ ?_⟩
  simpa using h (e.symm x)

/-- An endomorphism is the conjugate `e T e⁻¹` iff it intertwines `T` along `e`. -/
theorem _root_.LinearEquiv.eq_conj_iff (e : V ≃ₗ[R] V') {T : Module.End R V}
    {T' : Module.End R V'} : T' = e.conj T ↔ ∀ x, T' (e x) = e (T x) :=
  e.eq_arrowCongr_iff e

end Intertwine

/-- **The transpose along isometries**: if `e : E ≃ E'` and `f : F ≃ F'` carry the forms `B_E`,
`B_F` to `B_E'`, `B_F'`, the transpose of `f T e⁻¹` is `e T^T f⁻¹` (`transpose_congr`). -/
theorem ConcretePairing.transpose_arrowCongr_of_isometry {E E' F F' : Type*} [AddCommGroup E]
    [Module ℂ E] [AddCommGroup E'] [Module ℂ E'] [AddCommGroup F] [Module ℂ F] [AddCommGroup F']
    [Module ℂ F'] [FiniteDimensional ℂ E] [FiniteDimensional ℂ E'] [FiniteDimensional ℂ F]
    [FiniteDimensional ℂ F'] (e : E ≃ₗ[ℂ] E') (f : F ≃ₗ[ℂ] F') {BE : BilinForm ℂ E}
    {BF : BilinForm ℂ F} {BE' : BilinForm ℂ E'} {BF' : BilinForm ℂ F'} (hE : BE.Nondegenerate)
    (hE' : BE'.Nondegenerate) (he : ∀ x y, BE' (e x) (e y) = BE x y)
    (hf : ∀ x y, BF' (f x) (f y) = BF x y) (T : E →ₗ[ℂ] F) :
    transpose BE' BF' hE' (e.arrowCongr f T) = f.arrowCongr e (transpose BE BF hE T) := by
  have hBE : BE' = BilinForm.congr e BE := LinearMap.ext₂ fun x y ↦ by
    simpa using he (e.symm x) (e.symm y)
  have hBF : BF' = BilinForm.congr f BF := LinearMap.ext₂ fun x y ↦ by
    simpa using hf (f.symm x) (f.symm y)
  subst hBE hBF
  exact transpose_congr e f BF hE hE' T

/-- **The compressed inverse along a conjugation of the compressed operator**: if
`Π' = e Π e⁻¹` and `Π' T' Π' = e (Π T Π) e⁻¹` for idempotents `Π`, `Π'`, then
`cinv Π' T' = e (cinv Π T) e⁻¹` (`cinv` depends on `T` only through `Π T Π`). -/
theorem CompressedInverse.cinv_conj_of_compress {V V' : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] (e : V ≃ₗ[ℂ] V') {P T : Module.End ℂ V}
    {P' T' : Module.End ℂ V'} (hP : P * P = P) (hP' : P' * P' = P') (hPe : P' = e.conj P)
    (hT : P' * T' * P' = e.conj (P * T * P)) : cinv P' T' = e.conj (cinv P T) := by
  rw [RetainedSmallField.SignedPerm.cinv_compress _ T' hP', hT, hPe, cinv_conj,
    ← RetainedSmallField.SignedPerm.cinv_compress _ _ hP]

namespace PairConcrete

open Lattices SequenceIndex SequenceAverages SequenceOperators CompressedInverse ConcretePairing

variable {N : ℕ} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The transport data -/

/-- **The averages of two pairs are intertwined** along linear equivalences `e₀` of the `0`-forms,
`e₁` of the `1`-forms, `e_𝐁` of the functions on `𝐁` and `e_L` of the functions on the bonds of
the layers (Core, `def:operators`(ii), `def:landau-operators`(iii), `def:grid-maps`(iii)):
`Q'(d') e₀ = e_𝐁 Q'(d)`, `Q(d') e₁ = e_L Q(d)` and `𝖢^{(2)}(d')(e₁ ·, e₁ ·) = e_L 𝖢^{(2)}(d)`.
These are the analytic inputs of the covariance of the operators of `def:landau-operators`. -/
structure Data.AveragesTransport (d d' : Data S N)
    (e₀ : Form0 N (SequenceAverages.N0 S) ≃ₗ[ℂ] Form0 N (SequenceAverages.N0 S))
    (e₁ : Form1 N (SequenceAverages.N0 S) ≃ₗ[ℂ] Form1 N (SequenceAverages.N0 S))
    (eB : (BPt S → Matrix (Fin N) (Fin N) ℂ) ≃ₗ[ℂ] (BPt S → Matrix (Fin N) (Fin N) ℂ))
    (eL : (LBond S → Matrix (Fin N) (Fin N) ℂ) ≃ₗ[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)) :
    Prop where
  /-- `Q'(d') e₀ λ = e_𝐁 Q'(d) λ`. -/
  Qpseq_map : ∀ l, Qpseq S d'.inN d'.log d'.U (e₀ l) = eB (Qpseq S d.inN d.log d.U l)
  /-- `Q(d') e₁ A = e_L Q(d) A`. -/
  Qseq_map : ∀ A, Qseq S d'.inN d'.log d'.U (e₁ A) = eL (Qseq S d.inN d.log d.U A)
  /-- `𝖢^{(2)}(d')(e₁ A₁, e₁ A₂) = e_L 𝖢^{(2)}(d)(A₁, A₂)`. -/
  C2_map : ∀ A₁ A₂, C2 S d'.inN d'.log d'.U (e₁ A₁) (e₁ A₂) = eL (C2 S d.inN d.log d.U A₁ A₂)

/-- **The inputs of the operators of two pairs are intertwined** along linear equivalences `e₀`,
`e₁`, `e_𝐁`, `e_L` of the `0`-forms, the `1`-forms, the functions on `𝐁` and the functions on the
bonds of the layers (Core, `def:landau-operators`, the proof of `thm:unit-lattice`(iv)): the four
pairings are preserved; the compressions `π`, the covariant derivative `D`, the gauge defects `𝒟₁`
and (symmetrised) `𝒟₃`, the compressed Hessian `π Δ(U) π`, the constraint weights and the averages
are intertwined; and the current of `d'` is `e₁ J`.  Then every operator of
`def:landau-operators` is intertwined (`Transport.G1_eq`, `Transport.H1_eq`,
`Transport.blockOperator_eq`). -/
structure Data.Transport [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (d d' : Data S N)
    (e₀ : Form0 N (SequenceAverages.N0 S) ≃ₗ[ℂ] Form0 N (SequenceAverages.N0 S))
    (e₁ : Form1 N (SequenceAverages.N0 S) ≃ₗ[ℂ] Form1 N (SequenceAverages.N0 S))
    (eB : (BPt S → Matrix (Fin N) (Fin N) ℂ) ≃ₗ[ℂ] (BPt S → Matrix (Fin N) (Fin N) ℂ))
    (eL : (LBond S → Matrix (Fin N) (Fin N) ℂ) ≃ₗ[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)) :
    Prop extends d.AveragesTransport d' e₀ e₁ eB eL where
  /-- `e₀` preserves the pairing of the `0`-forms. -/
  pairForm0_map : ∀ l l', pairForm0 (aC S) (e₀ l) (e₀ l') = pairForm0 (aC S) l l'
  /-- `e₁` preserves the pairing of the `1`-forms. -/
  pairForm1_map : ∀ A B, pairForm1 (aC S) (e₁ A) (e₁ B) = pairForm1 (aC S) A B
  /-- `e_𝐁` preserves the pairing of the functions on `𝐁`. -/
  pairB_map : ∀ μ ν, pairB S N (eB μ) (eB ν) = pairB S N μ ν
  /-- `e_L` preserves the pairing of the functions on the bonds of the layers. -/
  pairLB_map : ∀ μ ν, pairLB S N (eL μ) (eL ν) = pairLB S N μ ν
  /-- The compressions of the `0`-forms are intertwined. -/
  piF0_map : ∀ l, piF0 hG d'.ΩD (e₀ l) = e₀ (piF0 hG d.ΩD l)
  /-- The compressions of the `1`-forms are intertwined. -/
  piF1_map : ∀ A, piF1 hG d'.ΩD (e₁ A) = e₁ (piF1 hG d.ΩD A)
  /-- The compressions of the functions on `𝐁` are intertwined. -/
  piB_map : ∀ μ, piFun hG (BPt S) (eB μ) = eB (piFun hG (BPt S) μ)
  /-- The compressions of the functions on the bonds of the layers are intertwined. -/
  piL_map : ∀ ν, piFun hG (LBond S) (eL ν) = eL (piFun hG (LBond S) ν)
  /-- `D_{U'} e₀ = e₁ D_U`. -/
  D0L_map : ∀ l, D0L (aC S) d'.U (e₀ l) = e₁ (D0L (aC S) d.U l)
  /-- `𝒟₁(U'; e₀ λ, e₁ B) = e₁ 𝒟₁(U; λ, B)`. -/
  defect1_map : ∀ l B, defect1 d'.U (e₀ l) (e₁ B) = e₁ (defect1 d.U l B)
  /-- The symmetrised `𝒟₃` is intertwined. -/
  defect3_map : ∀ l l', defect3 (aC S) d'.U (e₀ l) (e₀ l') + defect3 (aC S) d'.U (e₀ l') (e₀ l) =
    e₁ (defect3 (aC S) d.U l l' + defect3 (aC S) d.U l' l)
  /-- The compressed Hessian is intertwined: `π Δ(U') π e₁ = e₁ π Δ(U) π`. -/
  hess_map : ∀ A, piF1 hG d'.ΩD (hessLin (aC S) hG (aC_ne S) d'.U (e₁ (piF1 hG d.ΩD A))) =
    e₁ (piF1 hG d.ΩD (hessLin (aC S) hG (aC_ne S) d.U (piF1 hG d.ΩD A)))
  /-- The current of `d'` is `e₁ J`. -/
  J_eq : d'.J = e₁ d.J
  /-- The weights `𝖺_j a_y^{-2}` of `Q'^*𝖺Q'` are intertwined. -/
  weightB_map : ∀ μ,
    mulW (fun y : BPt S ↦ ((aseq d'.aa S.L y.1.1 : ℝ) : ℂ) * (((y.ay : ℝ) : ℂ) ^ 2)⁻¹) (eB μ) =
      eB (mulW (fun y : BPt S ↦ ((aseq d.aa S.L y.1.1 : ℝ) : ℂ) * (((y.ay : ℝ) : ℂ) ^ 2)⁻¹) μ)
  /-- The weights `𝖺 a_c^{-2}` of `Q^*𝖺Q` are intertwined. -/
  constraintMul_map : ∀ ν, constraintMul S d' (eL ν) = eL (constraintMul S d ν)

namespace Data.Transport

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {d d' : Data S N}
  {e₀ : Form0 N (SequenceAverages.N0 S) ≃ₗ[ℂ] Form0 N (SequenceAverages.N0 S)}
  {e₁ : Form1 N (SequenceAverages.N0 S) ≃ₗ[ℂ] Form1 N (SequenceAverages.N0 S)}
  {eB : (BPt S → Matrix (Fin N) (Fin N) ℂ) ≃ₗ[ℂ] (BPt S → Matrix (Fin N) (Fin N) ℂ)}
  {eL : (LBond S → Matrix (Fin N) (Fin N) ℂ) ≃ₗ[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
  (ht : d.Transport hG d' e₀ e₁ eB eL)

include ht

/-! ### The operators of the sequence -/

theorem Qpseq_eq : Qpseq S d'.inN d'.log d'.U = e₀.arrowCongr eB (Qpseq S d.inN d.log d.U) :=
  (e₀.eq_arrowCongr_iff eB).2 ht.Qpseq_map

theorem Qseq_eq : Qseq S d'.inN d'.log d'.U = e₁.arrowCongr eL (Qseq S d.inN d.log d.U) :=
  (e₁.eq_arrowCongr_iff eL).2 ht.Qseq_map

/-- **`Q'^*` is intertwined**, the transpose of `Q'` for pairings which the equivalences
preserve. -/
theorem QpseqStar_eq :
    QpseqStar S d'.inN d'.log d'.U = eB.arrowCongr e₀ (QpseqStar S d.inN d.log d.U) := by
  rw [QpseqStar, QpseqStar, ht.Qpseq_eq]
  exact transpose_arrowCongr_of_isometry _ _ _ _ ht.pairForm0_map ht.pairB_map _

/-- **`Q^*` is intertwined**, the transpose of `Q`. -/
theorem QseqStar_eq :
    QseqStar S d'.inN d'.log d'.U = eL.arrowCongr e₁ (QseqStar S d.inN d.log d.U) := by
  rw [QseqStar, QseqStar, ht.Qseq_eq]
  exact transpose_arrowCongr_of_isometry _ _ _ _ ht.pairForm1_map ht.pairLB_map _

theorem QpseqStar_map (μ : BPt S → Mat) :
    QpseqStar S d'.inN d'.log d'.U (eB μ) = e₀ (QpseqStar S d.inN d.log d.U μ) :=
  (eB.eq_arrowCongr_iff e₀).1 ht.QpseqStar_eq μ

theorem QseqStar_map (ν : LBond S → Mat) :
    QseqStar S d'.inN d'.log d'.U (eL ν) = e₁ (QseqStar S d.inN d.log d.U ν) :=
  (eL.eq_arrowCongr_iff e₁).1 ht.QseqStar_eq ν

/-- **`D^*` is intertwined**, the transpose of `D` (`D0L_transpose`). -/
theorem Ds1L_map (A : Form1 N (SequenceAverages.N0 S)) :
    Ds1L (aC S) d'.U (e₁ A) = e₀ (Ds1L (aC S) d.U A) := by
  rw [← sub_eq_zero]
  refine (pairForm0_nondegenerate (N := N) (a0_pos S)).2 _ fun l ↦ ?_
  obtain ⟨l, rfl⟩ := e₀.surjective l
  rw [map_sub, ← D0L_transpose, ht.D0L_map, ht.pairForm1_map, D0L_transpose, ht.pairForm0_map,
    sub_self]

theorem constraintOp0_map (l : Form0 N (SequenceAverages.N0 S)) :
    constraintOp0 S d'.inN d'.log d'.U d'.aa (e₀ l) =
      e₀ (constraintOp0 S d.inN d.log d.U d.aa l) := by
  simp only [constraintOp0, LinearMap.comp_apply, ht.Qpseq_map, ht.weightB_map, ht.QpseqStar_map]

theorem DeltaP_map (l : Form0 N (SequenceAverages.N0 S)) :
    DeltaP S d'.inN d'.log d'.U d'.aa (e₀ l) = e₀ (DeltaP S d.inN d.log d.U d.aa l) := by
  simp only [DeltaP, LinearMap.add_apply, LinearMap.comp_apply, ht.D0L_map, ht.Ds1L_map,
    ht.constraintOp0_map, map_add]

/-- **`G' = (Δ'_𝖺)^{-1}` is intertwined.** -/
theorem Gp_eq :
    Gp S hG d'.inN d'.log d'.U d'.aa d'.ΩD = e₀.conj (Gp S hG d.inN d.log d.U d.aa d.ΩD) := by
  rw [Gp, Gp, (e₀.eq_conj_iff).2 ht.piF0_map, (e₀.eq_conj_iff).2 ht.DeltaP_map, cinv_conj]

/-- **`R = π - P` is intertwined.** -/
theorem Rs_eq :
    Rs S hG d'.inN d'.log d'.U d'.aa d'.ΩD = e₀.conj (Rs S hG d.inN d.log d.U d.aa d.ΩD) := by
  rw [Rs, Rs, ← Rop_conj e₀ eB]
  congr 1
  exacts [(e₀.eq_conj_iff).2 ht.piF0_map, (eB.eq_conj_iff).2 ht.piB_map, ht.Gp_eq, ht.Qpseq_eq,
    ht.QpseqStar_eq]

theorem Gp_map (l : Form0 N (SequenceAverages.N0 S)) :
    Gp S hG d'.inN d'.log d'.U d'.aa d'.ΩD (e₀ l) = e₀ (Gp S hG d.inN d.log d.U d.aa d.ΩD l) :=
  (e₀.eq_conj_iff).1 ht.Gp_eq l

theorem Rs_map (l : Form0 N (SequenceAverages.N0 S)) :
    Rs S hG d'.inN d'.log d'.U d'.aa d'.ΩD (e₀ l) = e₀ (Rs S hG d.inN d.log d.U d.aa d.ΩD l) :=
  (e₀.eq_conj_iff).1 ht.Rs_eq l

/-! ### `Δ'_π`, `G_π` and `H` -/

/-- **`λ_A = G'RD^*A` is intertwined.** -/
theorem lamL_map (A : Form1 N (SequenceAverages.N0 S)) :
    lamL S hG d' (e₁ A) = e₀ (lamL S hG d A) := by
  simp only [lamL, LinearMap.comp_apply, ht.Ds1L_map, ht.Rs_map, ht.Gp_map]

/-- **`Δ'_π` is intertwined**: the symmetrisation of `⟨X(A, B), J⟩` is invariant
(`defect1_map`, the symmetrised `𝒟₃`, `J_eq`). -/
theorem DeltaPi_map (A : Form1 N (SequenceAverages.N0 S)) :
    DeltaPi S hG d' (e₁ A) = e₁ (DeltaPi S hG d A) := by
  refine RetainedSmallField.SignedPerm.symOp_conj_sym _ _ _ _ e₁.toLinearMap e₁.symm.toLinearMap
    e₁.apply_symm_apply ht.pairForm1_map (fun x y ↦ ?_) A
  simp only [LinearEquiv.coe_coe, betaPi, gaugeDefect, LinearMap.compr₂_apply,
    LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.id_apply, BilinForm.flip_apply,
    ht.lamL_map, ht.J_eq]
  rw [← LinearMap.map_add₂, ← LinearMap.map_add₂, add_add_add_comm, ht.defect1_map,
    ht.defect1_map, ht.defect3_map, ← map_add e₁, ← map_add e₁, ht.pairForm1_map, add_add_add_comm]

/-- `Q^*𝖺Q` is intertwined. -/
theorem constraintOp_map (A : Form1 N (SequenceAverages.N0 S)) :
    constraintOp S d'.inN d'.log d'.U d'.aa (e₁ A) =
      e₁ (constraintOp S d.inN d.log d.U d.aa A) := by
  simp only [constraintOp_eq_comp_constraintMul, LinearMap.comp_apply, ht.Qseq_map,
    ht.constraintMul_map, ht.QseqStar_map]

omit ht [NeZero N] in
/-- The compression of the `1`-forms is idempotent. -/
private theorem piF1_mul_self (D : Set (Site (SequenceAverages.N0 S))) :
    piF1 (N := N) hG D * piF1 hG D = piF1 hG D :=
  LinearMap.ext (piF1_idem hG D)

/-- The compression of `Δ_𝖺` is intertwined. -/
theorem DA_compress_map (A : Form1 N (SequenceAverages.N0 S)) :
    piF1 hG d'.ΩD (DA S hG d' (e₁ (piF1 hG d.ΩD A))) =
      e₁ (piF1 hG d.ΩD (DA S hG d (piF1 hG d.ΩD A))) := by
  simp only [DA, DeltaA, LinearMap.add_apply, LinearMap.comp_apply, map_add, ht.hess_map,
    ht.Ds1L_map, ht.Rs_map, ht.D0L_map, ht.piF1_map, ht.constraintOp_map]

/-- **`G_π = (Δ_𝖺 - Δ'_π)^{-1}` is intertwined.** -/
theorem Gpi_eq : Gpi S hG d' = e₁.conj (Gpi S hG d) := by
  refine cinv_conj_of_compress e₁ (piF1_mul_self _) (piF1_mul_self _)
    ((e₁.eq_conj_iff).2 ht.piF1_map) ((e₁.eq_conj_iff).2 fun A ↦ ?_)
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, map_sub, ht.piF1_map, ht.DA_compress_map,
    ht.DeltaPi_map]

/-- The pointwise form of `Gpi_eq`. -/
theorem Gpi_map (A : Form1 N (SequenceAverages.N0 S)) : Gpi S hG d' (e₁ A) = e₁ (Gpi S hG d A) :=
  (e₁.eq_conj_iff).1 ht.Gpi_eq A

/-- **`H = G_πQ^*(QG_πQ^*)^{-1}` is intertwined.** -/
theorem Hpi_eq : Hpi S hG d' = eL.arrowCongr e₁ (Hpi S hG d) := by
  rw [Hpi, Hpi, ← Hop_conj e₁ eL]
  congr 1
  exacts [(eL.eq_conj_iff).2 ht.piL_map, ht.Gpi_eq, ht.Qseq_eq, ht.QseqStar_eq]

theorem Hpi_map (ν : LBond S → Mat) : Hpi S hG d' (eL ν) = e₁ (Hpi S hG d ν) :=
  (eL.eq_arrowCongr_iff e₁).1 ht.Hpi_eq ν

/-! ### `Δ^{(2)}`, `𝒫`, `𝒫^T`, `Δ^{(2)}_π` -/

/-- **The form `2⟨H𝖢^{(2)}(A₁, A₂), J⟩` of `Δ^{(2)}` is invariant.** -/
theorem beta2_map (A₁ A₂ : Form1 N (SequenceAverages.N0 S)) :
    beta2 S hG d' (e₁ A₁) (e₁ A₂) = beta2 S hG d A₁ A₂ := by
  simp only [beta2, LinearMap.compr₂_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    ht.C2_map, ht.Hpi_map, map_smul, BilinForm.flip_apply, ht.J_eq, ht.pairForm1_map]

/-- **`Δ^{(2)}` is intertwined.** -/
theorem Delta2_map (A : Form1 N (SequenceAverages.N0 S)) :
    Delta2 S hG d' (e₁ A) = e₁ (Delta2 S hG d A) :=
  RetainedSmallField.SignedPerm.symOp_conj_sym _ _ _ _ e₁.toLinearMap e₁.symm.toLinearMap
    e₁.apply_symm_apply ht.pairForm1_map (fun x y ↦ by
      simp only [LinearEquiv.coe_coe, ht.beta2_map]) A

/-- **`𝒫 = I - DG'RD^*` is intertwined.** -/
theorem Pcal_map (A : Form1 N (SequenceAverages.N0 S)) :
    Pcal S hG d' (e₁ A) = e₁ (Pcal S hG d A) := by
  simp only [Pcal, LinearMap.sub_apply, one_apply_eq_self, LinearMap.comp_apply, ht.lamL_map,
    ht.D0L_map, map_sub]

/-- **`𝒫^T = I - DRG'D^*` is intertwined.** -/
theorem PcalT_map (A : Form1 N (SequenceAverages.N0 S)) :
    PcalT S hG d' (e₁ A) = e₁ (PcalT S hG d A) := by
  simp only [PcalT, LinearMap.sub_apply, one_apply_eq_self, LinearMap.comp_apply, ht.Ds1L_map,
    ht.Gp_map, ht.Rs_map, ht.D0L_map, map_sub]

/-- **`Δ^{(2)}_π = 𝒫^TΔ^{(2)}𝒫` is intertwined.** -/
theorem Delta2pi_map (A : Form1 N (SequenceAverages.N0 S)) :
    Delta2pi S hG d' (e₁ A) = e₁ (Delta2pi S hG d A) := by
  simp only [Delta2pi, LinearMap.comp_apply, ht.Pcal_map, ht.Delta2_map, ht.PcalT_map]

/-! ### `G_1`, `H_1`, `(QG_1Q^*)^{-1}` -/

/-- **`G_1 = (Δ_𝖺 - Δ'_π - Δ^{(2)}_π)^{-1}` is intertwined** (Core, `def:landau-operators`(iv),
the proof of `thm:unit-lattice`(iv)). -/
theorem G1_eq : G1 S hG d' = e₁.conj (G1 S hG d) := by
  refine cinv_conj_of_compress e₁ (piF1_mul_self _) (piF1_mul_self _)
    ((e₁.eq_conj_iff).2 ht.piF1_map) ((e₁.eq_conj_iff).2 fun A ↦ ?_)
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, map_sub, ht.piF1_map, ht.DA_compress_map,
    ht.DeltaPi_map, ht.Delta2pi_map]

theorem G1_map (A : Form1 N (SequenceAverages.N0 S)) : G1 S hG d' (e₁ A) = e₁ (G1 S hG d A) :=
  (e₁.eq_conj_iff).1 ht.G1_eq A

/-- **`H_1 = G_1Q^*(QG_1Q^*)^{-1}` is intertwined** (Core, `def:landau-operators`(iv), the proof
of `thm:unit-lattice`(iv)): `H_1(d') = e₁ H_1(d) e_L⁻¹`. -/
theorem H1_eq : H1 S hG d' = eL.arrowCongr e₁ (H1 S hG d) := by
  rw [H1, H1, ← Hop_conj e₁ eL]
  congr 1
  exacts [(eL.eq_conj_iff).2 ht.piL_map, ht.G1_eq, ht.Qseq_eq, ht.QseqStar_eq]

/-- The pointwise form of `H1_eq`. -/
theorem H1_map (ν : LBond S → Mat) : H1 S hG d' (eL ν) = e₁ (H1 S hG d ν) :=
  (eL.eq_arrowCongr_iff e₁).1 ht.H1_eq ν

/-- **`(QG_1Q^*)^{-1}` is intertwined** (Core, `def:landau-operators`(iv)). -/
theorem blockFormInverse_eq :
    blockFormInverse hG S d' = eL.conj (blockFormInverse hG S d) := by
  rw [blockFormInverse, blockFormInverse, ← cinv_conj eL]
  congr 1
  · exact (eL.eq_conj_iff).2 ht.piL_map
  · refine (eL.eq_conj_iff).2 fun ν ↦ ?_
    simp only [LinearMap.comp_apply, ht.QseqStar_map, ht.G1_map, ht.Qseq_map]

/-- **`(QG_1Q^*)^{-1} - 𝖺` is intertwined** (Core, `def:landau-operators`(iv), `def:unit-form`):
`e_L` conjugates the operator of the first term of `eq:unit-form` at `d` to that at `d'`. -/
theorem blockOperator_eq : blockOperator hG S d' = eL.conj (blockOperator hG S d) := by
  simp only [blockOperator]
  rw [map_sub, ht.blockFormInverse_eq, (eL.eq_conj_iff).2 ht.constraintMul_map]

/-- The pointwise form of `blockFormInverse_eq`. -/
theorem blockFormInverse_map (ν : LBond S → Mat) :
    blockFormInverse hG S d' (eL ν) = eL (blockFormInverse hG S d ν) :=
  (eL.eq_conj_iff).1 ht.blockFormInverse_eq ν

/-- The pointwise form of `blockOperator_eq`. -/
theorem blockOperator_map (ν : LBond S → Mat) :
    blockOperator hG S d' (eL ν) = eL (blockOperator hG S d ν) :=
  (eL.eq_conj_iff).1 ht.blockOperator_eq ν

end Data.Transport

end PairConcrete

end CoreLean
