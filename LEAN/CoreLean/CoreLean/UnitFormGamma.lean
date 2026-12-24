module

public import CoreLean.UnitFormFirstOp
public import CoreLean.UnitLatticeIVIsoGam

@[expose] public section

/-! # `lem:unit-form-walks`, (UF3): `eq:unit-form-zero`

At the second entry `𝐉 = 0` the form of the unit lattice is `⟨B, 𝔄B'⟩` for the pairing
`⟨B, B'⟩ = Σ_{μ,z} ntr(B_μ(z)B'_μ(z))` of the forms of `T^{(n)}` (`pairForm1 1`) and the operator
`𝔄 = Embᵀ firstOp(𝐔, 0) Emb + 𝒢`, `Emb = embB` (the data `a_n^{-1}B` on `𝖻(𝒪)`), `Embᵀ` its transpose for `pairLB`,
and `𝒢 = Σ_{y,x}B̃ᵀ_{y,x}B̃_{y,x}` the operator of `𝐆^{(2)}` (the term with `𝐉` vanishes). So
`Γ_S(𝐔, 0)ν = π(Cᵀ𝔄C R_Sν)` at the bonds of `S` (`gammaS_zero_apply`), `R_S = formOfDataL`, `Cᵀ` the transpose of
`C` for `⟨·, ·⟩`, `π` the projection to `𝔤^c` (the basis of `𝔤` is orthonormal for `ntr`, its elements Hermitian).
The transposes are `ConcretePairing.transpose`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The expansion in the basis of `𝔤` is the projection to `𝔤^c`**: `Σ_a ntr(e_aX)e_a = πX` for every matrix `X`
(`e_a` Hermitian; `X - πX` is orthogonal to `𝔤^c`). -/
lemma sum_ntr_smul_hsBasis_eq_proj (X : Mat) :
    ∑ a, ntr (((hsBasis hG a : ↥(lieSub hG)) : Mat) * X) • ((hsBasis hG a : ↥(lieSub hG)) : Mat) =
      piProj hG X := by
  have hherm : ∀ a, Matrix.conjTranspose ((hsBasis hG a : ↥(lieSub hG)) : Mat) =
      ((hsBasis hG a : ↥(lieSub hG)) : Mat) :=
    fun a => ((GaugeGroup.mem_lie_iff (G := G)).1 (hsBasis hG a : ↥(lieSub hG)).2).2
  have hlieC : ∀ a, ((hsBasis hG a : ↥(lieSub hG)) : Mat) ∈ G.lieC :=
    fun a => ((GaugeGroup.mem_lie_iff (G := G)).1 (hsBasis hG a : ↥(lieSub hG)).2).1
  have hsplit : X = piProj hG X + (X - piProj hG X) := by abel
  have hperp : piProj hG (X - piProj hG X) = 0 := by
    have h := proj_add hG (piProj hG X) (X - piProj hG X)
    rw [← hsplit, piProj_idem] at h
    have h' : piProj hG X + piProj hG (X - piProj hG X) = piProj hG X + 0 := by rw [add_zero]; exact h.symm
    exact add_left_cancel h'
  have e : ∀ a, ntr (((hsBasis hG a : ↥(lieSub hG)) : Mat) * X) =
      ntr (Matrix.conjTranspose ((hsBasis hG a : ↥(lieSub hG)) : Mat) * piProj hG X) := fun a => by
    conv_lhs => rw [hsplit]
    rw [Matrix.mul_add, ntr_add', ntr_mul_of_proj_zero hG hperp (hlieC a), add_zero, hherm a]
  simp only [e]
  exact sum_ntr_smul_hsBasis_lieC hG (proj_mem hG X)

variable (S : SeqDom) (n : ℕ)

local notation "Fm" => Form1 N (nn (hS S) S.mT S.k n)
local notation "Dat" => (LBond (oldSeq S n) → Mat)

/-- The pairing `⟨B, B'⟩ = Σ_{μ,z} ntr(B_μ(z)B'_μ(z))` of the forms of `T^{(n)}`. -/
abbrev pF : LinearMap.BilinForm ℂ Fm := pairForm1 (1 : ℂ)

lemma pF_nondegenerate : (pF (N := N) S n).Nondegenerate := by
  have h := pairForm1_nondegenerate (N := N) (n := nn (hS S) S.mT S.k n) (r := 1) one_pos
  simpa using h

/-- `embB` as a linear map. -/
def embBL : Fm →ₗ[ℂ] Dat where
  toFun := embB S n
  map_add' := embB_add S n
  map_smul' := embB_smul S n

/-- The pairing `ntr(XY)` of matrices. -/
def ntrP : LinearMap.BilinForm ℂ Mat := (LinearMap.mul ℂ Mat).compr₂ (ntrL (N := N) : Mat →L[ℂ] ℂ).toLinearMap

omit [NeZero N] in
lemma ntrP_apply (X Y : Mat) : ntrP (N := N) X Y = ntr (X * Y) := by
  simp [ntrP, ntrL_apply]

/-- `B̃_{y,x}` transposed: `⟨B̃ᵀZ, B⟩ = ntr(ZB̃(B))`. -/
def btilT (V : Config N (nn (hS S) S.mT S.k n)) (y : Site (nn (hS S) S.mT S.k n)) (x : BlockPaths.Pts (hS S)) :
    Mat →ₗ[ℂ] Fm :=
  transpose (pF S n) (ntrP (N := N)) (pF_nondegenerate S n) (Btil V y (hS S) x).toLinearMap

open Classical in
/-- **The operator `𝒢` of `𝐆^{(2)}`**: `⟨B, 𝒢B'⟩ = 𝐆^{(2)}(B, B')`. -/
def g2op (V : Config N (nn (hS S) S.mT S.k n)) : Fm →ₗ[ℂ] Fm :=
  ∑ y ∈ Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) => levelPoint S (n + 1) y ∈ S.Γ (n + 1)),
    ∑ x ∈ Finset.univ.filter (fun x : BlockPaths.Pts (hS S) => BlockPaths.offP (hS S) x ≠ 0),
      btilT S n V (up (hS S) S.mT S.k n y) x ∘ₗ (Btil V (up (hS S) S.mT S.k n y) (hS S) x).toLinearMap

lemma g2op_spec (V : Config N (nn (hS S) S.mT S.k n)) (B B' : Fm) :
    pF S n B (g2op S n V B') = G2bil S n V B B' := by
  classical
  simp only [g2op, G2bil, LinearMap.sum_apply, map_sum, LinearMap.comp_apply]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [pairForm1_symm, btilT, transpose_spec, ntrP_apply, ntr_mul_comm]
  rfl

/-- **The operator `𝔄` of the form at `𝐉 = 0`**: `Embᵀ firstOp(𝐔, 0) Emb + 𝒢`. -/
def formOp (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (V : Config N (nn (hS S) S.mT S.k n)) : Fm →ₗ[ℂ] Fm :=
  transpose (pF S n) (pairLB (oldSeq S n) N) (pF_nondegenerate S n) (embBL S n) ∘ₗ
    firstOp hG S n ΩD U 0 ∘ₗ embBL S n + g2op S n V

/-- **`eq:unit-form` at `𝐉 = 0`**: `⟨B, Δ^{(n)}B'⟩ = ⟨B, 𝔄B'⟩`. -/
lemma unitBil_zero_eq (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (B B' : Fm) :
    unitBil hG S n ΩD U 0 σ B B' = pF S n B (formOp hG S n ΩD U σ.Vref B') := by
  simp only [unitBil, formOp, LinearMap.add_apply, LinearMap.comp_apply, map_add, map_zero, mul_zero, sub_zero,
    g2op_spec]
  congr 1
  rw [pairForm1_symm, transpose_spec, pairLB_symm]
  rfl

/-- The transpose of `C` for `⟨·, ·⟩`. -/
def cmapT {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) : Fm →ₗ[ℂ] Fm :=
  transpose (pF S n) (pF S n) (pF_nondegenerate S n) (CmapL σ)

open Classical in
/-- **`eq:unit-form-zero`** (UF3): at the bonds of `S`, `Γ_S(𝐔, 0)ν = π(Cᵀ𝔄C R_Sν)`; zero elsewhere. -/
theorem gammaS_zero_apply (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))
    (ν : Dat) (c : LBond (oldSeq S n)) :
    GammaS hG S n ΩD U 0 σ Sb ν c =
      if h : ∃ b ∈ Sb, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1 then
        piProj hG ((cmapT S n σ) (formOp hG S n ΩD U σ.Vref (CmapL σ (formOfDataL S n Sb ν)))
          h.choose.1 h.choose.2)
      else 0 := by
  classical
  simp only [GammaS, GammaSL, LinearMap.coe_toContinuousLinearMap', LinearMap.pi_apply]
  split_ifs with h
  · rw [← sum_ntr_smul_hsBasis_eq_proj hG]
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    show unitBil hG S n ΩD U 0 σ _ _ = _
    rw [unitBil_zero_eq, pairForm1_symm]
    change pF S n _ (CmapL σ _) = _
    rw [← transpose_spec (pF S n) (pF S n) (pF_nondegenerate S n) (CmapL σ), pairForm1_apply']
    rw [Finset.sum_eq_single h.choose.1 (fun μ _ hμ => by
      simp [wpair_apply, deltaB_apply, hμ, ntr]) (by simp)]
    rw [wpair_apply, Finset.sum_eq_single h.choose.2 (fun z _ hz => by
      simp [deltaB_apply, hz, ntr]) (by simp)]
    simp [deltaB_apply, cmapT, ntr_mul_comm]
  · rfl

end WalkFamilies
end CoreLean

end
