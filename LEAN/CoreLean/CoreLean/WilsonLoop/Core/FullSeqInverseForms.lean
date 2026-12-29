module

public import CoreLean.RetainedUnitPoincare
public import CoreLean.WilsonLoop.Core.BlockInverseForm
public import CoreLean.WilsonLoop.Core.FreeHessianKernel
public import CoreLean.WilsonLoop.Core.FullSeqReFormOperator

/-!
# The forms of the inverses of `def:operators` on a sequence with one layer

On a full sequence of the order `p` all the blocks have the same spacing `a_p`
(`Lattices.SeqDom.IsFull`). There the kernel bounds of `thm:propagators` and `thm:landau-operators`
for the Green operators `G_π`, `G_1`, for `(QG_1Q^*)⁻¹` and for `(Q'G'²Q'^*)⁻¹` bound the quadratic
forms of the real compressions of these operators in the `ℓ²` norm: by the test of Schur the forms
are at most `C a_p²`, `C a_p⁻²` and `C a_p⁻⁴` times the squared norm, with `C` depending on the
constants of the kernel bounds, on `L` and on `N` only. These are upper bounds of inverses, that is
lower bounds of the operators `Δ_𝖺 - Δ'_π - …`, `QG_1Q^*` and `Q'G'²Q'^*`.

## Main definitions

* `WilsonLoop.landauLayerInverse`: `(Q G_π Q^*)⁻¹` on the torus, at the pair `(U, J(U))` and
  `𝖺 = 1`.

## Main statements

For a full sequence of the order `p` and `c₁ = c₁(1/2, δ)` of `lem:summation`:

* `Lattices.SeqDom.IsFull.inner_compressForm1L2_le`: `⟨f, F f⟩ ≤ N² B c₁ a_p² ‖f‖²` for a symmetric
  operator `F` with the Green bounds of `thm:landau-operators`(iii).
* `Lattices.SeqDom.IsFull.inner_compressL2_retainedLayerInverseL_le`:
  `⟨z, (QFQ^*)⁻¹ z⟩ ≤ 8 √N B c₁ a_p⁻² ‖z‖²` from the kernel bound of `(QFQ^*)⁻¹`; the same for the
  bilinear form at a complex pair is `norm_pairLB_retainedLayerInverseL_valL2_le`, and
  `sp_sq_mul_inner_compressL2_retainedLayerInverseL` reads its real part as matrix elements.
* `Lattices.SeqDom.IsFull.inner_compressL2_blockInvD_le`:
  `⟨z, (Q'G'²Q'^*)⁻¹ z⟩ ≤ √N B c₁ a_p⁻⁴ ‖z‖²` from the kernel bound of `(Q'G'²Q'^*)⁻¹`.

## References

* Core `def:operators`(ii)–(iv), `thm:propagators`(vii), `def:landau-operators`(iv),
  `thm:landau-operators`(iii), `lem:summation`; the proof of `thm:unit-lattice`
  (`eq:unit-poincare`).
-/

@[expose] public section

open scoped RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup Lattices PairConcrete SequenceIndex WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **`(Q G_π Q^*)⁻¹` on the torus at the pair `(U, J(U))`** (Core `def:landau-operators`(iii),
(iv)): the inverse on the bonds of the layers of the average of the Green operator
`G_π = (Δ_𝖺 - Δ'_π)⁻¹`, for the torus as the Dirichlet domain and `𝖺 = 1`. -/
def landauLayerInverse (S : SeqDom) (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) :
    Module.End ℂ (LBond S → Matrix (Fin N) (Fin N) ℂ) :=
  retainedLayerInverseL hG Set.univ U (dirichletGpi S hG
    (retainedFunctionalData Set.univ U (current (PairConcrete.aC S) hG U)))

end CoreLean.WilsonLoop

namespace CoreLean.Lattices.SeqDom.IsFull

open GaugeGroup GaugeGroup.LieSpace SequenceIndex SequenceAverages SequenceOperators SFBounds
  WalkLocal WilsonLoop ConcretePairing

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {p : ℕ}
  (h : S.IsFull p) {δ B : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ ↦ LogM (W : Mat)

omit [NeZero N] in
/-- The squared `ℓ²` norm of a `𝔤`-valued function is the sum of the squared Hilbert–Schmidt norms
of its values. -/
theorem _root_.CoreLean.GaugeGroup.LieSpace.sum_hs_valL2_sq {ι : Type*} [Fintype ι]
    (f : LieSpace.L2 hG ι) : ∑ i, hs (valL2 hG ι f i) ^ 2 = ‖f‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

include h

omit [NeZero N] in
/-- The spacing of every block of a full sequence of the order `p` is `a_p`. -/
theorem vectorBlockSpacing_eq (x : Site (SequenceAverages.N0 S)) :
    vectorBlockSpacing S x = sp S.L S.k p := by
  change a0 S * (S.L : ℝ) ^ S.toDomSeq.sc x = (S.L : ℝ) ^ p * a0 S
  rw [h.sc_eq, mul_comm]

/-- **The form of a Green operator on a full sequence** (Core `thm:landau-operators`(iii), the bound
of Poincaré `eq:unit-poincare`): an operator `F` on the `1`-forms, symmetric for the pairing, with
the Green bounds at the constants `δ`, `B` satisfies `⟨f, F f⟩ ≤ N² B c₁(1/2, δ) a_p² ‖f‖²` on the
`𝔤`-valued forms (upstream's test of Schur over the blocks, `RetainedUnit.green_cell_le`). -/
theorem inner_compressForm1L2_le {U V : Config N (SequenceAverages.N0 S)}
    {F : Module.End ℂ (Form1 N (SequenceAverages.N0 S))} {β₀ ε Bβ B'₀ B'β : ℝ}
    (hF : RetainedLandauGreenBounds U V F δ β₀ ε B Bβ B'₀ B'β) (hB : 0 ≤ B) (hδ : 0 < δ)
    (hsymm : ∀ A C, pairForm1 (PairConcrete.aC S) (F A) C = pairForm1 (PairConcrete.aC S) A (F C))
    (hRM : summationR1 S.L (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (f : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S))) :
    ⟪f, compressForm1L2 hG (F.restrictScalars ℝ) f⟫ ≤
      (N : ℝ) ^ 2 * (B * summationC1 S.L (1 / 2) δ) * sp S.L S.k p ^ 2 * ‖f‖ ^ 2 := by
  let u := valForm1L2 hG _ f
  have hk := RetainedUnit.green_cell_le S U V F hF hB hsymm (sum_exp_dB_le hδ hRM) u
  have hs : ∑ x, vectorBlockSpacing S x ^ 2 * ∑ i, hs2 (u i x) = sp S.L S.k p ^ 2 * ‖f‖ ^ 2 := by
    simp only [h.vectorBlockSpacing_eq]
    rw [← Finset.mul_sum, Finset.sum_comm, ← sum_hs_valL2_sq, Fintype.sum_prod_type]
    simp only [hs_sq]
    rfl
  have hi : (∑ x, ∑ i, ntr (u i x * F u i x)).re =
      ⟪f, compressForm1L2 hG (F.restrictScalars ℝ) f⟫ := by
    have := re_wpair_valL2 hG (fun _ ↦ 1) f (Function.uncurry (F u))
    simp only [wpair_apply, Complex.ofReal_one, one_mul, Fintype.sum_prod_type] at this
    rw [Finset.sum_comm, PiLp.inner_apply, Fintype.sum_prod_type]
    exact this
  rw [← hi]
  refine (Complex.re_le_norm _).trans (hk.trans_eq ?_)
  rw [hs]
  ring

omit [NeZero N] in
/-- **The matrix elements of `(QFQ^*)⁻¹` on a full sequence are real parts of its complex bilinear
form**: `a_p² ⟨z', (QFQ^*)⁻¹ z⟩ = Re ⟨a_p⁻¹ z', (QFQ^*)⁻¹ a_p⁻¹ z⟩` for the pairing of the layer
(`pairLB`, with the weights `a_p⁴`). -/
theorem sp_sq_mul_inner_compressL2_retainedLayerInverseL {ΩD : Set (Tor (ellT S.L S.mT))}
    {V : Config N (SequenceAverages.N0 S)} {F : Module.End ℂ (Form1 N (SequenceAverages.N0 S))}
    (z' z : LieSpace.L2 hG (LBond S)) :
    sp S.L S.k p ^ 2 *
        ⟪z', compressL2 hG ((retainedLayerInverseL hG ΩD V F).restrictScalars ℝ) z⟫ =
      (pairLB S N ((sp S.L S.k p)⁻¹ • valL2 hG _ z')
        (retainedLayerInverseL hG ΩD V F ((sp S.L S.k p)⁻¹ • valL2 hG _ z))).re := by
  have ha : 0 < sp S.L S.k p := sp_pos S.Lpos p
  have hi := h.re_pairLB_valL2 (hG := hG) ((sp S.L S.k p)⁻¹ • z')
    (retainedLayerInverseL hG ΩD V F (valL2 hG _ ((sp S.L S.k p)⁻¹ • z)))
  have hj : projL2 hG (LBond S) (retainedLayerInverseL hG ΩD V F
      (valL2 hG _ ((sp S.L S.k p)⁻¹ • z))) = (sp S.L S.k p)⁻¹ •
        compressL2 hG ((retainedLayerInverseL hG ΩD V F).restrictScalars ℝ) z := by
    rw [← map_smul]
    rfl
  rw [hj, real_inner_smul_left, real_inner_smul_right, map_smul (valL2 hG _),
    map_smul (valL2 hG _)] at hi
  rw [hi]
  field_simp

/-- **The bilinear form of `(QFQ^*)⁻¹` on a full sequence** (Core `def:landau-operators`(iv),
`thm:landau-operators`(iii)): where the kernel of the inverse is bounded with the constants `δ`,
`B`, `|⟨a_p⁻¹ z', (QFQ^*)⁻¹ a_p⁻¹ z⟩| ≤ 8 √N B c₁(1/2, δ) ‖z'‖ ‖z‖` on the `𝔤`-valued functions on
the bonds of the layer (`WilsonLoop.norm_pairLB_retainedLayerInverseL_le_mul`).  The pair may be
complex. -/
theorem norm_pairLB_retainedLayerInverseL_valL2_le {ΩD : Set (Tor (ellT S.L S.mT))}
    {V : Config N (SequenceAverages.N0 S)} {F : Module.End ℂ (Form1 N (SequenceAverages.N0 S))}
    (hK : RetainedLandauLayerKernelBounds hG ΩD V F δ B) (hB : 0 ≤ B) (hδ : 0 < δ)
    (hL : S.L ≤ S.R * S.L ^ S.mM)
    (hRM : summationR1 S.L (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (z' z : LieSpace.L2 hG (LBond S)) :
    ‖pairLB S N ((sp S.L S.k p)⁻¹ • valL2 hG _ z')
        (retainedLayerInverseL hG ΩD V F ((sp S.L S.k p)⁻¹ • valL2 hG _ z))‖ ≤
      8 * √N * B * summationC1 S.L (1 / 2) δ * (‖z'‖ * ‖z‖) := by
  have hk := norm_pairLB_retainedLayerInverseL_le_mul hK hB hL hδ hRM (sp_pos S.Lpos p)
    (valL2 hG _ z') (valL2 hG _ z)
    (fun c ↦ G.lie_subset_lieC (valL2_apply_mem z c)) fun c _ ↦ h.ac_eq c
  rwa [sum_hs_valL2_sq, sum_hs_valL2_sq, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at hk

/-- **The form of `(QFQ^*)⁻¹` on a full sequence** (Core `def:landau-operators`(iv),
`thm:landau-operators`(iii)): where the kernel of the inverse is bounded with the constants `δ`,
`B`, `⟨z, (QFQ^*)⁻¹ z⟩ ≤ 8 √N B c₁(1/2, δ) a_p⁻² ‖z‖²` on the `𝔤`-valued functions on the bonds of
the layer (`norm_pairLB_retainedLayerInverseL_valL2_le`). -/
theorem inner_compressL2_retainedLayerInverseL_le {ΩD : Set (Tor (ellT S.L S.mT))}
    {V : Config N (SequenceAverages.N0 S)} {F : Module.End ℂ (Form1 N (SequenceAverages.N0 S))}
    (hK : RetainedLandauLayerKernelBounds hG ΩD V F δ B) (hB : 0 ≤ B) (hδ : 0 < δ)
    (hL : S.L ≤ S.R * S.L ^ S.mM)
    (hRM : summationR1 S.L (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (z : LieSpace.L2 hG (LBond S)) :
    ⟪z, compressL2 hG ((retainedLayerInverseL hG ΩD V F).restrictScalars ℝ) z⟫ ≤
      8 * √N * B * summationC1 S.L (1 / 2) δ * (sp S.L S.k p ^ 2)⁻¹ * ‖z‖ ^ 2 := by
  have hle := (h.sp_sq_mul_inner_compressL2_retainedLayerInverseL z z).trans_le
    ((Complex.re_le_norm _).trans
      (h.norm_pairLB_retainedLayerInverseL_valL2_le hK hB hδ hL hRM z z))
  refine ((le_div_iff₀' (pow_pos (sp_pos S.Lpos p) 2)).2 hle).trans_eq ?_
  ring

/-- **The form of `(Q'G'²Q'^*)⁻¹` on a full sequence** (Core `def:operators`(iii),
`thm:propagators`(vii)): where its kernel is bounded with the constants `δ`, `B`,
`⟨z, (Q'G'²Q'^*)⁻¹ z⟩ ≤ √N B c₁(1/2, δ) a_p⁻⁴ ‖z‖²` on the `𝔤`-valued functions on the points of
the layer (`WilsonLoop.norm_pairB_blockInvD_le`). -/
theorem inner_compressL2_blockInvD_le {V : Config N (SequenceAverages.N0 S)}
    {D : Set (Site (SequenceAverages.N0 S))} (hK : HasBlockInverseKernelBound hG V D δ B)
    (hB : 0 ≤ B) (hδ : 0 < δ)
    (hRM : summationR1 S.L (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (z : LieSpace.L2 hG (BPt S)) :
    ⟪z, compressL2 hG ((blockInvD S hG (fun _ ↦ True) logM V 1 D).restrictScalars ℝ) z⟫ ≤
      √N * B * summationC1 S.L (1 / 2) δ * (sp S.L S.k p ^ 4)⁻¹ * ‖z‖ ^ 2 := by
  have ha : 0 < sp S.L S.k p := sp_pos S.Lpos p
  have hk := norm_pairB_blockInvD_le hK hB hδ hRM (valL2 hG _ z)
  rw [sum_hs_valL2_sq] at hk
  have hi : (pairB S N (blockInvD S hG (fun _ ↦ True) logM V 1 D (valL2 hG _ z))
      (valL2 hG _ z)).re = sp S.L S.k p ^ 4 *
        ⟪z, compressL2 hG ((blockInvD S hG (fun _ ↦ True) logM V 1 D).restrictScalars ℝ) z⟫ := by
    rw [pairB, CriticalConcrete.pairF, wpair_symm, re_wpair_valL2 hG (fun y : BPt S ↦ y.ay ^ 4),
      PiLp.inner_apply, Finset.mul_sum]
    simp only [h.ay_eq]
    rfl
  have hle := hi.symm.trans_le ((Complex.re_le_norm _).trans hk)
  refine (le_div_iff₀' (pow_pos ha 4)).2 hle |>.trans_eq ?_
  ring

end CoreLean.Lattices.SeqDom.IsFull
