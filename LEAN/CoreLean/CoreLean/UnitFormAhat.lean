module

public import CoreLean.UnitFormData

@[expose] public section

/-! # `lem:unit-form-walks`, (UF3c): the operator `Â` of the form on the data

The bonds of the layers carried by the bonds of `𝖻(𝒪)` have the scale `n`, hence the spacing `a_n` (`ac_of_fromBO`).
`Emb = embB` is `a_n^{-1}1_{𝖻(𝒪)}` after `R_{𝖻(𝒪)}` (`embB_formOfData`), and its transpose for `pairLB` is `a_n³` at the
bonds of `𝖻(𝒪)` (`embT_apply`, `embT_apply_not`), so that

`Âν = a_n³1_{𝖻(𝒪)} firstOp(𝐔, 0)(a_n^{-1}1_{𝖻(𝒪)}ν) + liftF 𝒢 R_{𝖻(𝒪)}ν` (`ahat_apply`),

which with `firstOp_zero_eq` is the operator `a_n²1_{𝖻(𝒪)}Y^{-1}1_{𝖻(𝒪)} - 1_{𝖻(𝒪)} + 𝒢` of `eq:unit-form-zero`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

open scoped Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {n : ℕ}

local notation "Fm" => Form1 N (nn (hS S) S.mT S.k n)
local notation "Dat" => (LBond (oldSeq S n) → Mat)
local notation "Bd" => Fin 4 × Site (nn (hS S) S.mT S.k n)

/-- The bonds carried by `𝖻(𝒪)` have the spacing `a_n`. -/
lemma ac_of_fromBO {c : LBond (oldSeq S n)} (hc : FromBO S n c) : c.ac = sp S.L S.k n := by
  obtain ⟨b, _, hb⟩ := hc
  unfold LBond.ac
  rw [← hb]
  rfl

lemma sp_pos' : 0 < sp S.L S.k n := Lattices.sp_pos (k := S.k) S.Lpos n

/-- `1_{𝖻(𝒪)}` on the data. -/
lemma restrS_bO_apply (ν : Dat) (c : LBond (oldSeq S n)) :
    restrS S n (bO S n) ν c = if FromBO S n c then ν c else 0 := by
  rw [restrS_apply]
  by_cases hc : FromBO S n c
  · rw [if_pos (show ∃ b ∈ bO S n, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1 from hc),
      if_pos hc]
  · rw [if_neg (show ¬ ∃ b ∈ bO S n, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1 from hc),
      if_neg hc]

/-- `Emb δ_bZ = δ_{c_b}(a_n^{-1}Z)` for `b ∈ 𝖻(𝒪)`. -/
lemma embB_deltaB (hn : n < S.k) {b : Bd} (hb : b ∈ bO S n) (Z : Mat) :
    embB S n (deltaB b Z) = Pi.single (lbOf hn b hb) ((((sp S.L S.k n : ℝ) : ℂ))⁻¹ • Z) := by
  funext c
  by_cases hc : FromBO S n c
  · rw [embB_of_fromBO S n _ c hc, ac_of_fromBO hc, deltaB_apply]
    by_cases he : hc.choose = b
    · have hcb : c = lbOf hn b hb := (lbOf_eq (he ▸ hc.choose_spec.2)).symm
      subst hcb
      rw [if_pos ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩, Pi.single_eq_same]
    · have hne : c ≠ lbOf hn b hb := fun h' => he (fromBO_choose_eq hc (by rw [h']; rfl))
      rw [if_neg fun h' => he (Prod.ext h'.1 h'.2), Pi.single_eq_of_ne hne, smul_zero]
  · rw [embB_eq_zero_of_not S n _ c hc, Pi.single_eq_of_ne fun h' => hc (by rw [h']; exact fromBO_lbOf hn hb)]

/-- `Emb δ_bZ = 0` for `b ∉ 𝖻(𝒪)`. -/
lemma embB_deltaB_not {b : Bd} (hb : b ∉ bO S n) (Z : Mat) : embB S n (deltaB b Z) = 0 := by
  funext c
  by_cases hc : FromBO S n c
  · rw [embB_of_fromBO S n _ c hc, deltaB_apply, if_neg, smul_zero]
    · rfl
    · rintro ⟨e1, e2⟩
      exact hb (by rw [show b = hc.choose from Prod.ext e1.symm e2.symm]; exact hc.choose_spec.1)
  · rw [embB_eq_zero_of_not S n _ c hc]
    rfl

variable (S n) in
/-- The transpose of `Emb` for `⟨·, ·⟩` and `pairLB`. -/
def embT : Dat →ₗ[ℂ] Fm :=
  transpose (pF S n) (pairLB (oldSeq S n) N) (pF_nondegenerate S n) (embBL S n)

lemma embT_spec (X : Dat) (A : Fm) : pF S n (embT S n X) A = pairLB (oldSeq S n) N X (embB S n A) :=
  transpose_spec _ _ _ _ X A

/-- **`Embᵀ = a_n³` at the bonds of `𝖻(𝒪)`.** -/
lemma embT_apply (hn : n < S.k) (X : Dat) {b : Bd} (hb : b ∈ bO S n) :
    embT S n X b.1 b.2 = (((sp S.L S.k n ^ 3 : ℝ) : ℂ)) • X (lbOf hn b hb) := by
  refine eq_of_ntr_mul fun Z => ?_
  rw [← pF_deltaB, pairForm1_symm, embT_spec, embB_deltaB hn hb, pairLB_apply']
  rw [Finset.sum_eq_single (lbOf hn b hb) (fun c' _ hc' => by
      rw [Pi.single_eq_of_ne hc', Matrix.mul_zero]; simp [ntr]) (by simp)]
  rw [Pi.single_eq_same, ac_of_fromBO (fromBO_lbOf hn hb), Matrix.mul_smul, Matrix.mul_smul, ntr_smul, ntr_smul,
    ntr_mul_comm]
  have ha : (((sp S.L S.k n : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.2 sp_pos'.ne'
  push_cast
  field_simp

/-- `Embᵀ = 0` off `𝖻(𝒪)`. -/
lemma embT_apply_not (X : Dat) {b : Bd} (hb : b ∉ bO S n) : embT S n X b.1 b.2 = 0 := by
  refine eq_of_ntr_mul fun Z => ?_
  rw [← pF_deltaB, pairForm1_symm, embT_spec, embB_deltaB_not hb, map_zero, Matrix.mul_zero]
  simp [ntr]

/-- **`Emb R_{𝖻(𝒪)} = a_n^{-1}1_{𝖻(𝒪)}`.** -/
lemma embB_formOfData (hn : n < S.k) (ν : Dat) :
    embB S n (formOfDataL S n (bO S n) ν) = (((sp S.L S.k n : ℝ) : ℂ))⁻¹ • restrS S n (bO S n) ν := by
  funext c
  rw [Pi.smul_apply, restrS_bO_apply]
  by_cases hc : FromBO S n c
  · rw [embB_of_fromBO S n _ c hc, if_pos hc, ac_of_fromBO hc]
    congr 1
    have hb := hc.choose_spec.1
    rw [show formOfDataL S n (bO S n) ν hc.choose.1 hc.choose.2 = ν (lbOf hn hc.choose hb) from
      formOfDataL_of_mem hn subset_rfl ν (b := hc.choose) hb, lbOf_eq hc.choose_spec.2]
  · rw [embB_eq_zero_of_not S n _ c hc, if_neg hc, smul_zero]

/-- `liftF Embᵀ = a_n³1_{𝖻(𝒪)}`. -/
lemma liftFL_embT (hn : n < S.k) (X : Dat) (c : LBond (oldSeq S n)) :
    liftFL S n (embT S n X) c = (((sp S.L S.k n ^ 3 : ℝ) : ℂ)) • restrS S n (bO S n) X c := by
  rw [restrS_bO_apply]
  by_cases hc : FromBO S n c
  · rw [liftFL_of hc, if_pos hc, embT_apply hn X hc.choose_spec.1, lbOf_eq hc.choose_spec.2]
  · rw [liftFL_of_not hc, if_neg hc, smul_zero]

variable (hG : G.LieInput)

/-- **`Â` on the data** (UF3c): `Âν = a_n³1_{𝖻(𝒪)}firstOp(𝐔, 0)(a_n^{-1}1_{𝖻(𝒪)}ν) + liftF𝒢R_{𝖻(𝒪)}ν`. -/
theorem ahat_apply (hn : n < S.k) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (V : Config N (nn (hS S) S.mT S.k n)) (ν : Dat) :
    ahat S n hG ΩD U V ν = (((sp S.L S.k n ^ 3 : ℝ) : ℂ)) • restrS S n (bO S n)
        (firstOp hG S n ΩD U 0 ((((sp S.L S.k n : ℝ) : ℂ))⁻¹ • restrS S n (bO S n) ν)) +
      liftFL S n (g2op S n V (formOfDataL S n (bO S n) ν)) := by
  funext c
  show liftFL S n (formOp hG S n ΩD U V (formOfDataL S n (bO S n) ν)) c = _
  simp only [formOp, LinearMap.add_apply, LinearMap.comp_apply, map_add, Pi.add_apply, Pi.smul_apply]
  congr 1
  change liftFL S n (embT S n (firstOp hG S n ΩD U 0 (embB S n (formOfDataL S n (bO S n) ν)))) c = _
  rw [liftFL_embT hn, embB_formOfData hn]

end WalkFamilies
end CoreLean

end
