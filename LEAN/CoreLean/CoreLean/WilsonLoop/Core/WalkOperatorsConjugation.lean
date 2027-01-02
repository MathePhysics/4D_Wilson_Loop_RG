module

public import CoreLean.PairDirichletSecondOperators
public import CoreLean.SecondOperatorWalksIII
public import CoreLean.WilsonLoop.Core.AveragesConjugation
public import CoreLean.WilsonLoop.Core.CompressedInverseStar
public import CoreLean.WilsonLoop.Core.LayerInverseStar
public import CoreLean.WilsonLoop.Core.PairSpaceConj
public import CoreLean.WilsonLoop.Core.SequenceBondAverageOne
public import CoreLean.WilsonLoop.Core.WalkKindsAdjoint

/-!
# The operators of the walks commute with the conjugation of quadruples

The conjugate of a quadruple `Φ = (U, K, ψ, p)` is `Φ̄ = ((U^*)⁻¹, K^*, ψ^*, p^*)` (Core
`lem:real-walk-families`).  At the configurations of Core `thm:walks` the operators `H`, `H₀` and
`G̃` of Core `prop:parameter-field`(i), and the lift `GQ^*` from which `H₀ = GQ^*(QGQ^*)⁻¹` is
formed, satisfy `T(Φ̄)f^* = (T(Φ)f)^*`.  This is what the real version `½(K(Φ)f + (K(Φ̄)f^*)^*)` of
a family `K` needs to expand the same operator at a configuration which is not real
(`Core/ConjugateExpansions.lean`).

## Main definitions

* `WalkFamilies.AreOperatorsEquivariant`: the relation for `H`, `GQ^*` and `G̃`.

## Main statements

* `hessLin_conjC`: the Hessian `Δ(U)` at the conjugate of a configuration.
* `WalkFamilies.HasConjugateAverages.areOperatorsEquivariant`: where the averages commute with the
  conjugation, so do the three operators, for every second entry of the quadruple.
* `WalkFamilies.HasConjugateAverages.dirichletH0_star`: so does `H₀`.
* `WalkFamilies.exists_operatorsEquivariant`: they do at the configurations of Core `thm:walks`.

## Implementation notes

`Ad_Ū X^* = (Ad_U X)^*` gives the relation for the differences, the Hessian, and the pairing with
the second entry, at every configuration.  For the averages it is `HasConjugateAverages`.  The
inverses, the transposes, and the symmetric operators keep the relation
(`Core/CompressedInverseStar.lean`, and `Core/LayerInverseStar.lean` for the inverse in `H₀`).  No
inverse is asked to exist.  `H₀` is stated apart from `AreOperatorsEquivariant`, since it is formed
for a set of blocks and the operators there for any set of sites.

## References

* Core `lem:real-walk-families`, `prop:parameter-field`(i), `thm:walks`, `def:operators`,
  `def:landau-operators`, `def:hessian`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SequenceAverages SequenceIndex SequenceOperators PairConcrete ConcretePairing
  CompressedInverse ConjAlgebra WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The differences and the Hessian -/

section Differences

variable {n : ℕ} [NeZero n] {a : ℂ} (ha : star a = a) (U : Config N n)
include ha

/-- `D_Ū λ^* = (D_U λ)^*`. -/
theorem D0L_conjC (l : Form0 N n) : D0L a (conjC U) (star l) = star (D0L a U l) :=
  funext fun μ ↦ funext fun x ↦ Dfw_conjC ha U μ l x

/-- `D^*_Ū A^* = (D^*_U A)^*` on `1`-forms. -/
theorem Ds1L_conjC (A : Form1 N n) : Ds1L a (conjC U) (star A) = star (Ds1L a U A) := by
  funext x
  simp only [Ds1L_apply, Ds1, Pi.star_apply, star_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ Dbw_conjC ha U μ (A μ) x

/-- `D_Ū A^* = (D_U A)^*` on `1`-forms. -/
theorem D1_conjC (A : Form1 N n) : D1 a (conjC U) (star A) = star (D1 a U A) := by
  funext μ ν x
  simp only [D1, Pi.star_apply, star_sub]
  exact congrArg₂ (· - ·) (Dfw_conjC ha U μ (A ν) x) (Dfw_conjC ha U ν (A μ) x)

omit ha [NeZero n]

/-- `Re W̄ = (Re W)^*` for `Re W = ½(W + W⁻¹)` and `W̄ = (W^*)⁻¹`. -/
theorem reW_conjU (W : GLN) : reW (conjU W) = (reW W)ᴴ := by
  have h : (((conjU W)⁻¹ : GLN) : Mat) = (W : Mat)ᴴ := by
    rw [show (conjU W)⁻¹ = star W from inv_inv _]
    rfl
  rw [reW, reW, h, coe_conjU_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, add_comm]
  congr 1
  norm_num

/-- `[X^*, Y^*] = -[X, Y]^*`. -/
theorem brk_conjTranspose (X Y : Mat) : brk Xᴴ Yᴴ = -(brk X Y)ᴴ := by
  simp only [brk, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, neg_sub]

/-- The commutator form of a plaquette at the adjoints. -/
theorem commPBil_star (B B' : Fin 4 → Mat) : commPBil (star B) (star B') = -(commPBil B B')ᴴ := by
  simp only [commPBil, plaqPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Pi.star_apply, Matrix.star_eq_conjTranspose, brk_conjTranspose, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_zero, star_inv₀, star_ofNat, ← smul_neg]
  congr 1
  abel

/-- The transported values on a plaquette at the conjugate configuration. -/
theorem pexp_conjC (A : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    pexp (star A) (conjC U) μ ν x = star (pexp A U μ ν x) := by
  funext i
  fin_cases i
  · rfl
  · exact Ad_conjU _ _
  · exact (congrArg _ (Matrix.conjTranspose_neg _).symm).trans (Ad_conjU _ _)
  · exact (Matrix.conjTranspose_neg _).symm

include ha
variable [NeZero n]

/-- The term of a plaquette of the Hessian form at the conjugate configuration. -/
theorem hessTermBil_conjC (A B : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    hessTermBil a (star A) (star B) (conjC U) μ ν x = star (hessTermBil a A B U μ ν x) := by
  have h₁ (X Y W : Mat) : ntr (((2 : ℂ)⁻¹ • (Xᴴ * Yᴴ + Yᴴ * Xᴴ)) * (Wᴴ - 1)) =
      star (ntr (((2 : ℂ)⁻¹ • (X * Y + Y * X)) * (W - 1))) := by
    rw [Complex.star_def, ← ntr_conjTranspose, Matrix.conjTranspose_mul, ntr_mul_comm]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_one, star_inv₀, star_ofNat]
    rw [add_comm (Xᴴ * Yᴴ)]
  have h₂ (C W : Mat) : ntr (-Cᴴ * Wᴴ) = -star (ntr (C * W)) := by
    rw [neg_mul, ntr_neg, Complex.star_def, ← ntr_conjTranspose, Matrix.conjTranspose_mul,
      ntr_mul_comm]
  have h₃ : D1 a (conjC U) (star A) μ ν x = (D1 a U A μ ν x)ᴴ :=
    congrFun (congrFun (congrFun (D1_conjC ha U A) μ) ν) x
  have h₄ : D1 a (conjC U) (star B) μ ν x = (D1 a U B μ ν x)ᴴ :=
    congrFun (congrFun (congrFun (D1_conjC ha U B) μ) ν) x
  rw [hessTermBil, hessTermBil, h₃, h₄, pexp_conjC, pexp_conjC, commPBil_star, plaq_conjC,
    reW_conjU, imW_conjU, h₁, h₂, star_add, star_mul', star_mul', star_mul', star_pow, star_pow, ha,
    Complex.star_def, Complex.conj_I]
  ring

/-- The form `β(A, B) = ⟨B, Δ'(U)A⟩` of the Hessian at the conjugate configuration. -/
theorem hessBil_conjC (A B : Form1 N n) :
    hessBil a (star A) (star B) (conjC U) = star (hessBil a A B U) := by
  simp only [hessBil, star_sum, apply_ite star, star_zero, hessTermBil_conjC ha]

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- The part `Δ'(U)` of the Hessian at the conjugate configuration. -/
theorem hessOp'_conjC (ha₀ : a ≠ 0) (A : Form1 N n) :
    hessOp' a hG (conjC U) (star A) = star (hessOp' a hG U A) := by
  funext μ x
  have hm := GaugeGroup.conjTranspose_mem_lieC (hessOp'_mem a hG U A μ x)
  refine congrArg Subtype.val (trPairing_injective hG (a₁ := ⟨_, hessOp'_mem a hG _ _ μ x⟩)
    (a₂ := ⟨_, hm⟩) (LinearMap.ext fun Z ↦ mul_left_cancel₀ (pow_ne_zero 4 ha₀) ?_))
  -- both sides have the same pairing with every `Z` in `𝔤^c`
  have hs : single1 μ x Z.val = star (single1 (n := n) μ x Z.valᴴ) := by
    simp only [single1, Pi.star_single, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
  have h := hessOp'_spec a hG ha₀ U A μ x (GaugeGroup.conjTranspose_mem_lieC Z.2)
  refine (hessOp'_spec a hG ha₀ (conjC U) (star A) μ x Z.2).trans ?_
  change _ = a ^ 4 * ntr (Z.val * (hessOp' a hG U A μ x)ᴴ)
  rw [hs, hessBil_conjC ha, ← h, star_mul', star_pow, ha, Complex.star_def,
    ← ntr_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ntr_mul_comm]

/-- **The Hessian at the conjugate configuration**: `Δ(Ū)A^* = (Δ(U)A)^*` (Core `def:hessian`). -/
theorem hessLin_conjC (ha₀ : a ≠ 0) (A : Form1 N n) :
    hessLin a hG ha₀ (conjC U) (star A) = star (hessLin a hG ha₀ U A) := by
  change Ds2 a (conjC U) (D1 a (conjC U) (star A)) + hessOp' a hG (conjC U) (star A) =
    star (Ds2 a U (D1 a U A) + hessOp' a hG U A)
  rw [hessOp'_conjC ha U hG ha₀, D1_conjC ha, star_add]
  exact congrArg (· + _) (funext fun μ ↦ funext fun x ↦ Ds2_conjC ha U (D1 a U A) μ x)

end Differences

/-! ### The compressions and the gauge defect -/

/-- The multiplication by real weights commutes with the star. -/
theorem ConcretePairing.mulW_star {ι : Type*} {v : ι → ℂ} (hv : ∀ i, star (v i) = v i)
    (f : ι → Mat) : mulW v (star f) = star (mulW v f) :=
  funext fun i ↦ by
    change v i • star (f i) = star (v i • f i)
    rw [star_smul, hv]

section Compressions

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom)

theorem SFBounds.piB_star (D : Set (Site (SequenceAverages.N0 S))) (f : BPt S → Mat) :
    SFBounds.piB S hG D (star f) = star (SFBounds.piB S hG D f) := by
  funext y
  simp only [SFBounds.piB, LinearMap.coe_mk, AddHom.coe_mk, Pi.star_apply]
  split_ifs
  · exact proj_conjTranspose hG _
  · exact (star_zero _).symm

theorem BlockFormDirichlet.piRet_star (ΩD : Set (Tor (ellT S.L S.mT))) (f : LBond S → Mat) :
    BlockFormDirichlet.piRet hG S ΩD (star f) = star (BlockFormDirichlet.piRet hG S ΩD f) := by
  funext c
  simp only [BlockFormDirichlet.piRet, LinearMap.coe_mk, AddHom.coe_mk, Pi.star_apply]
  split_ifs
  · exact proj_conjTranspose hG _
  · exact (star_zero _).symm

end Compressions

section Defect

variable {n : ℕ} [NeZero n] {a : ℂ} (U : Config N n)

omit [NeZero n] in
/-- `i[X^*, Y^*] = (i[X, Y])^*`. -/
theorem I_smul_brk_star (X Y : Mat) :
    Complex.I • brk (star X) (star Y) = star (Complex.I • brk X Y) := by
  rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, brk_conjTranspose, star_smul,
    Complex.star_def, Complex.conj_I, neg_smul, smul_neg, Matrix.star_eq_conjTranspose]

omit [NeZero n] in
theorem PairConcrete.defect1_conjC (l : Form0 N n) (B : Form1 N n) :
    defect1 (conjC U) (star l) (star B) = star (defect1 U l B) := by
  funext μ x
  change Complex.I • brk (star (l x)) (star (B μ x)) -
      Complex.I • brk (star (B μ x)) (Ad (conjU (U μ x)) (l (x + unit n μ))ᴴ) =
    star (Complex.I • brk (l x) (B μ x) -
      Complex.I • brk (B μ x) (Ad (U μ x) (l (x + unit n μ))))
  rw [Ad_conjU, ← Matrix.star_eq_conjTranspose, I_smul_brk_star, I_smul_brk_star, star_sub]

theorem PairConcrete.defect3_conjC (ha : star a = a) (l l' : Form0 N n) :
    defect3 a (conjC U) (star l) (star l') = star (defect3 a U l l') := by
  funext μ x
  have h : D0 a (conjC U) (star l') μ x = star (D0 a U l' μ x) := Dfw_conjC ha U μ l' x
  change -(Complex.I • brk (star (l x)) (D0 a (conjC U) (star l') μ x)) =
    star (-(Complex.I • brk (l x) (D0 a U l' μ x)))
  rw [h, I_smul_brk_star, star_neg]

end Defect

/-! ### The operators at a quadruple -/

namespace WalkFamilies

open SFBounds WalkBridge WalkLocal

variable [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
  (D : Set (Site (SequenceAverages.N0 S)))

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- **The operators of the walks commute with the conjugation of quadruples** (Core
`lem:real-walk-families`, for the operators and not for the terms of the families): `H`, the lift
`GQ^*` of the data, and `G̃` on the sources in divergence form.  It is the hypothesis under which
the real version of a family expands the same operator at a quadruple which is not real. -/
structure AreOperatorsEquivariant (hG : G.LieInput) {S : SeqDom}
    (D : Set (Site (SequenceAverages.N0 S))) (Φ : Quad S N) : Prop where
  /-- `H(Φ̄)ν^* = (H(Φ)ν)^*`. -/
  H : ∀ ν, hpiD hG D Φ.conj ((dataConj hG S).star ν) = (formConj hG S 1).star (hpiD hG D Φ ν)
  /-- `G(Ū)Q^*(Ū)ν^* = (G(U)Q^*(U)ν)^*`. -/
  lift : ∀ ν, GsD S hG (fun _ ↦ True) (fun W ↦ LogM W.val) Φ.conj.U 1 D (aC_ne S)
      (QseqStar S (fun _ ↦ True) (fun W ↦ LogM W.val) Φ.conj.U ((dataConj hG S).star ν)) =
    (formConj hG S 1).star (GsD S hG (fun _ ↦ True) (fun W ↦ LogM W.val) Φ.U 1 D (aC_ne S)
      (QseqStar S (fun _ ↦ True) (fun W ↦ LogM W.val) Φ.U ν))
  /-- `G̃(Φ̄)f_{𝔰^*}(Ū) = (G̃(Φ)f_𝔰(U))^*`. -/
  green : ∀ f, gtD hG D Φ.conj (fSource Φ.conj.U ((sourceConj hG S 1).star f)) =
    (formConj hG S 1).star (gtD hG D Φ (fSource Φ.U f))

namespace HasConjugateAverages

variable {U : Config N (SequenceAverages.N0 S)} {Φ : Quad S N}

omit [NeZero N] in
theorem scalarStar (h : HasConjugateAverages S U) (μ : BPt S → Mat) :
    QpseqStar S (fun _ ↦ True) logM (conjCfg U) (star μ) =
      star (QpseqStar S (fun _ ↦ True) logM U μ) :=
  transpose_star_of _ (pairForm0_star_star _) (pairB_star_star S) h.scalar μ

omit [NeZero N] in
theorem formStar (h : HasConjugateAverages S U) (ν : LBond S → Mat) :
    QseqStar S (fun _ ↦ True) logM (conjCfg U) (star ν) =
      star (QseqStar S (fun _ ↦ True) logM U ν) :=
  transpose_star_of _ (pairForm1_star_star _) (pairLB_star_star S) h.form ν

/-- `G'(Ū)λ^* = (G'(U)λ)^*`. -/
theorem Gp_star (h : HasConjugateAverages S U) (l : Form0 N (SequenceAverages.N0 S)) :
    Gp S hG (fun _ ↦ True) logM (conjCfg U) 1 D (star l) =
      star (Gp S hG (fun _ ↦ True) logM U 1 D l) := by
  refine cinv_star_of (piF0_star hG D) (fun l ↦ ?_) l
  change Ds1L (aC S) (conjC U) (D0L (aC S) (conjC U) (star l)) +
      QpseqStar S (fun _ ↦ True) logM (conjCfg U)
        (mulW _ (Qpseq S (fun _ ↦ True) logM (conjCfg U) (star l))) =
    star (Ds1L (aC S) U (D0L (aC S) U l) + QpseqStar S (fun _ ↦ True) logM U
      (mulW _ (Qpseq S (fun _ ↦ True) logM U l)))
  rw [D0L_conjC star_aC, Ds1L_conjC star_aC, h.scalar, mulW_star (fun _ ↦ by simp), h.scalarStar,
    star_add]

/-- `R(Ū)λ^* = (R(U)λ)^*`. -/
theorem RsD_star (h : HasConjugateAverages S U) (l : Form0 N (SequenceAverages.N0 S)) :
    RsD S hG (fun _ ↦ True) logM (conjCfg U) 1 D (star l) =
      star (RsD S hG (fun _ ↦ True) logM U 1 D l) :=
  Rop_star_of (piF0_star hG D) (piB_star hG S D) (h.Gp_star hG D) h.scalar h.scalarStar l

/-- `Δ_𝖺(Ū)A^* = (Δ_𝖺(U)A)^*`. -/
theorem DeltaAD_star (h : HasConjugateAverages S U) (A : Form1 N (SequenceAverages.N0 S)) :
    DeltaAD S hG (fun _ ↦ True) logM (conjCfg U) 1 D (aC_ne S) (star A) =
      star (DeltaAD S hG (fun _ ↦ True) logM U 1 D (aC_ne S) A) := by
  change hessLin (aC S) hG (aC_ne S) (conjC U) (star A) +
      D0L (aC S) (conjC U) (RsD S hG (fun _ ↦ True) logM (conjCfg U) 1 D
        (Ds1L (aC S) (conjC U) (star A))) +
      QseqStar S (fun _ ↦ True) logM (conjCfg U)
        (mulW _ (Qseq S (fun _ ↦ True) logM (conjCfg U) (star A))) =
    star (hessLin (aC S) hG (aC_ne S) U A +
      D0L (aC S) U (RsD S hG (fun _ ↦ True) logM U 1 D (Ds1L (aC S) U A)) +
      QseqStar S (fun _ ↦ True) logM U (mulW _ (Qseq S (fun _ ↦ True) logM U A)))
  rw [hessLin_conjC star_aC, Ds1L_conjC star_aC, h.RsD_star, D0L_conjC star_aC, h.form,
    mulW_star (fun _ ↦ by simp), h.formStar, star_add, star_add]

/-- **`G(Ū)A^* = (G(U)A)^*`.** -/
theorem GsD_star (h : HasConjugateAverages S U) (A : Form1 N (SequenceAverages.N0 S)) :
    GsD S hG (fun _ ↦ True) logM (conjCfg U) 1 D (aC_ne S) (star A) =
      star (GsD S hG (fun _ ↦ True) logM U 1 D (aC_ne S) A) :=
  cinv_star_of (piF1_star hG D) (h.DeltaAD_star hG D) A

omit [NeZero N] in
/-- The pairing with the second entry of a quadruple. -/
private theorem pairForm1_J_conj (Φ : Quad S N) (A : Form1 N (SequenceAverages.N0 S)) :
    pairForm1 (aC S) (star A) Φ.conj.J = star (pairForm1 (aC S) A Φ.J) := by
  rw [show Φ.conj.J = star Φ.J from funext fun μ ↦ funext fun x ↦ Quad.J_conj Φ μ x]
  exact pairForm1_star_star _ A Φ.J

/-- `λ_{A^*}(Φ̄) = λ_A(Φ)^*` for the gauge function `λ_A = G'RD^*A`. -/
theorem lamD_star (h : HasConjugateAverages S Φ.U) (A : Form1 N (SequenceAverages.N0 S)) :
    lamD hG D Φ.conj (star A) = star (lamD hG D Φ A) := by
  change Gp S hG (fun _ ↦ True) logM (conjCfg Φ.U) 1 D (RsD S hG (fun _ ↦ True) logM
      (conjCfg Φ.U) 1 D (Ds1L (aC S) (conjC Φ.U) (star A))) =
    star (Gp S hG (fun _ ↦ True) logM Φ.U 1 D (RsD S hG (fun _ ↦ True) logM Φ.U 1 D
      (Ds1L (aC S) Φ.U A)))
  rw [Ds1L_conjC star_aC, h.RsD_star, h.Gp_star]

/-- `Δ'_π(Φ̄)A^* = (Δ'_π(Φ)A)^*`. -/
theorem deltaPiD_star (h : HasConjugateAverages S Φ.U) (A : Form1 N (SequenceAverages.N0 S)) :
    deltaPiD hG D Φ.conj (star A) = star (deltaPiD hG D Φ A) := by
  refine symOp_star_of _ (pairForm1_star_star _) (fun A B ↦ ?_) A
  change pairForm1 (aC S) (defect1 (conjC Φ.U) (lamD hG D Φ.conj (star A)) (star B) +
      defect3 (aC S) (conjC Φ.U) (lamD hG D Φ.conj (star A)) (lamD hG D Φ.conj (star B))) Φ.conj.J =
    star (pairForm1 (aC S) (defect1 Φ.U (lamD hG D Φ A) B +
      defect3 (aC S) Φ.U (lamD hG D Φ A) (lamD hG D Φ B)) Φ.J)
  rw [h.lamD_star, h.lamD_star, defect1_conjC, defect3_conjC _ star_aC, ← star_add,
    pairForm1_J_conj]

/-- `G_π(Φ̄)A^* = (G_π(Φ)A)^*`. -/
theorem gpiD_star (h : HasConjugateAverages S Φ.U) (A : Form1 N (SequenceAverages.N0 S)) :
    gpiD hG D Φ.conj (star A) = star (gpiD hG D Φ A) :=
  cinv_star_of (piF1_star hG D) (fun A ↦ by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, h.deltaPiD_star, star_sub]
    exact congrArg (· - _) (h.DeltaAD_star hG D A)) A

/-- **`H(Φ̄)ν^* = (H(Φ)ν)^*`.** -/
theorem hpiD_star (h : HasConjugateAverages S Φ.U) (ν : LBond S → Mat) :
    hpiD hG D Φ.conj (star ν) = star (hpiD hG D Φ ν) :=
  Hop_star_of (BlockFormDirichlet.piRet_star hG S _) (h.gpiD_star hG D) h.form h.formStar ν

/-- `Δ^{(2)}(Φ̄)A^* = (Δ^{(2)}(Φ)A)^*`. -/
theorem delta2D_star (h : HasConjugateAverages S Φ.U) (A : Form1 N (SequenceAverages.N0 S)) :
    delta2D hG D Φ.conj (star A) = star (delta2D hG D Φ A) := by
  refine symOp_star_of _ (pairForm1_star_star _) (fun A B ↦ ?_) A
  change pairForm1 (aC S) ((2 : ℂ) • hpiD hG D Φ.conj
      (PairConcrete.C2 S (fun _ ↦ True) logM (conjCfg Φ.U) (star A) (star B))) Φ.conj.J =
    star (pairForm1 (aC S) ((2 : ℂ) • hpiD hG D Φ
      (PairConcrete.C2 S (fun _ ↦ True) logM Φ.U A B)) Φ.J)
  rw [h.quadratic, h.hpiD_star, ← pairForm1_J_conj, star_smul, star_ofNat]

/-- `G_c(Φ̄)A^* = (G_c(Φ)A)^*`. -/
theorem gcD_star (h : HasConjugateAverages S Φ.U) (A : Form1 N (SequenceAverages.N0 S)) :
    gcD hG D Φ.conj (star A) = star (gcD hG D Φ A) :=
  cinv_star_of (piF1_star hG D) (fun A ↦ by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, h.delta2D_star, star_sub]
    exact congrArg (· - _) (h.DeltaAD_star hG D A)) A

/-- **`G̃(Φ̄)A^* = (G̃(Φ)A)^*`.** -/
theorem gtD_star (h : HasConjugateAverages S Φ.U) (A : Form1 N (SequenceAverages.N0 S)) :
    gtD hG D Φ.conj (star A) = star (gtD hG D Φ A) :=
  Gtop_star_of (BlockFormDirichlet.piRet_star hG S _) (h.gcD_star hG D) h.form h.formStar A

/-- **Where the averages commute with the conjugation, so do the operators of the walks**, for every
second entry of the quadruple and every domain. -/
theorem areOperatorsEquivariant (h : HasConjugateAverages S Φ.U) :
    AreOperatorsEquivariant hG D Φ where
  H := h.hpiD_star hG D
  lift ν := (congrArg _ (h.formStar ν)).trans (h.GsD_star hG D _)
  green f := (congrArg _ (fSource_sourceConj hG 1 Φ.U f)).trans (h.gtD_star hG D _)

/-- **`H₀(Ū)ν^* = (H₀(U)ν)^*`** for `H₀ = GQ^*(QGQ^*)⁻¹` (Core `prop:parameter-field`, proof of
(i)), for every Dirichlet domain. -/
theorem dirichletH0_star (h : HasConjugateAverages S U) (ΩD : Set (Tor (ellT S.L S.mT)))
    (ν : LBond S → Mat) :
    dirichletH0 hG ΩD (conjCfg U) (star ν) = star (dirichletH0 hG ΩD U ν) := by
  simp only [dirichletH0, LinearMap.comp_apply]
  rw [retainedLayerInverseL_star_of hG h.form h.formStar (h.GsD_star hG _), h.formStar,
    h.GsD_star hG]

end HasConjugateAverages

/-- **The operators of the walks commute with the conjugation of quadruples at the configurations of
Core `thm:walks`** (Core `lem:real-walk-families`, `prop:parameter-field`(i)): there is a number
`a`, depending on `L` and `G` only, such that the conjugate of a configuration of `thm:walks` with
the constant `a` is one, and `H`, `H₀`, `G̃` and `GQ^*` satisfy `T(Φ̄)f^* = (T(Φ)f)^*`.  Nothing is
asked of the entries `K`, `ψ` and `p` of the quadruple, nor of the size of the walk blocks. -/
theorem exists_operatorsEquivariant (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → 2 ≤ S.mT → 21 * S.L ≤ S.R →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))}, S.IsWide ΩD →
      ∀ Φ : Quad S N, WalkConfig G S ΩD a Φ.U →
        WalkConfig G S ΩD a Φ.conj.U ∧ AreOperatorsEquivariant hG (S.ef ⁻¹' ΩD) Φ ∧
          ∀ ν, dirichletH0 hG ΩD Φ.conj.U ((dataConj hG S).star ν) =
            (formConj hG S 1).star (dirichletH0 hG ΩD Φ.U ν) := by
  obtain ⟨a, ha, h⟩ := exists_hasConjugateAverages G hGc hconn L hL
  refine ⟨a, ha, fun S hS hmT hR ΩD hΩ Φ hΦ ↦ ?_⟩
  have hU := h S hS hmT hR hΩ Φ.U hΦ
  exact ⟨hΦ.conjCfg, hU.areOperatorsEquivariant hG _, hU.dirichletH0_star hG ΩD⟩

end WalkFamilies

end CoreLean

end
