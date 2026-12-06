import CoreLean.RetainedFluctuationJacobian
import CoreLean.PairConcrete
import CoreLean.RetainedLandauOperatorsFinal
import CoreLean.RetainedLandauBox
import CoreLean.UnitFormTrivial
import CoreLean.CoarseTwoLayers
import CoreLean.RetainedUnitLinearisingStep

/-!
# `def:unit-form`, `lem:unit-form-trivial`

BALABAN_CORE.tex (`5897e58756b5`), `def:unit-form`, `lem:unit-form-trivial`. Plan: `SECTION10_PLAN.md`, A5, (U1)–(U5).

* `oldSeq S n`: the old sequence of a step, the domains `Ω_j` for `j ≤ n` and `∅` for `j > n` (the old sequence has no
  domain of the index `n + 1`); its operators `G₁`, `H₁` enter `def:unit-form`.
-/

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Lattices MultiscaleAverages RetainedGauge SequenceAverages SequenceIndex BlockPaths AverageHolo

/-! ### The old sequence -/

open Classical in
/-- **The old sequence of a step**: `Ω'_j = Ω_j` for `j ≤ n` and `Ω'_j = ∅` for `j > n`. -/
def oldSeq (S : SeqDom) (n : ℕ) : SeqDom where
  L := S.L
  L_odd := S.L_odd
  three_le_L := S.three_le_L
  k := S.k
  mT := S.mT
  one_le_mT := S.one_le_mT
  mM := S.mM
  mM_le := S.mM_le
  R := S.R
  one_le_R := S.one_le_R
  Ω j := if j ≤ n then S.Ω j else ∅
  Ω_zero := by simp only [zero_le, if_true]; exact S.Ω_zero
  Ω_succ j := by
    by_cases hj : j + 1 ≤ n
    · rw [if_pos hj, if_pos (by omega)]; exact S.Ω_succ j
    · rw [if_neg hj]; exact empty_subset _
  Ω_top j hj := by
    split_ifs
    · exact S.Ω_top j hj
    · rfl
  cubes j hj1 hjk := by
    by_cases hj : j ≤ n
    · simp only [if_pos hj]; exact S.cubes j hj1 hjk
    · simp only [if_neg hj]
      exact ⟨∅, empty_subset _, by simp⟩
  sep j hj1 hjk hc hne := by
    have hj1n : j + 1 ≤ n := by
      by_contra h
      simp only [if_neg h] at hne
      exact Set.not_nonempty_empty hne
    simp only [if_pos hj1n, if_pos (show j ≤ n by omega)] at hc hne ⊢
    exact S.sep j hj1 hjk hc hne

lemma oldSeq_Ω_le (S : SeqDom) {n j : ℕ} (hj : j ≤ n) : (oldSeq S n).Ω j = S.Ω j := by
  simp only [oldSeq, if_pos hj]

lemma oldSeq_Ω_gt (S : SeqDom) {n j : ℕ} (hj : n < j) : (oldSeq S n).Ω j = ∅ := by
  simp only [oldSeq, if_neg (show ¬ j ≤ n by omega)]
  rfl

local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

/-- **A bond of `𝖻(𝒪)` is a bond of the layer `n` of the old sequence**: one end lies in `𝒪 = Ω_{n+1} ⊆ Ω_n`, and the
old sequence has no domain of the index `n + 1`. -/
lemma isLayerBond_bO {S : SeqDom} {n : ℕ} (hn : n < S.k) {b : Fin 4 × Level[S,n]} (hb : b ∈ bO S n) :
    SequenceIndex.IsLayerBond (oldSeq S n) (n, levelPoint S n b.2, b.1) := by
  refine ⟨hn.le, levelPoint_mem_lattice S hn.le b.2, ?_, ?_, ?_⟩
  · show levelPoint S n b.2 ∈ (oldSeq S n).Ω n ∨
      levelPoint S n b.2 + SequenceIndex.step S n b.1 ∈ (oldSeq S n).Ω n
    rw [oldSeq_Ω_le S le_rfl]
    rcases hb with hb | hb
    · exact Or.inl (S.Ω_succ n hb)
    · right
      rw [RetainedInteriorStraddling.levelPoint_step S hn.le] at hb
      exact S.Ω_succ n hb
  · show levelPoint S n b.2 ∉ (oldSeq S n).Ω (n + 1)
    rw [oldSeq_Ω_gt S (Nat.lt_succ_self n)]; exact Set.notMem_empty _
  · show levelPoint S n b.2 + SequenceIndex.step S n b.1 ∉ (oldSeq S n).Ω (n + 1)
    rw [oldSeq_Ω_gt S (Nat.lt_succ_self n)]; exact Set.notMem_empty _

/-! ### (U1) `def:unit-form` -/

section Form

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

open Classical in
/-- **A function on `𝖻(𝒪)` as a function on the bonds of the layers of the old sequence**: `a_n^{-1}B` on `𝖻(𝒪)`,
zero elsewhere. -/
def embB (S : SeqDom) (n : ℕ) (B : Form1 N (nn (hS S) S.mT S.k n)) : LBond (oldSeq S n) → Mat := fun c =>
  if hc : ∃ b ∈ bO S n, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1 then
    (((c.ac : ℝ) : ℂ))⁻¹ • B hc.choose.1 hc.choose.2
  else 0

/-- **The part of the first order of the transport**: `B̃(y, x)` of `def:unit-form`(i), the derivative at `0` of
`B ↦ (1/i)log((e^{iB}V)(y, x)V(y, x)⁻¹)`. -/
def Btil {n : ℕ} [NeZero n] (V : Config N n) (y : Site n) (h : ℕ) (x : Pts h) : Form1 N n →L[ℂ] Mat :=
  fderiv ℂ (fun B => (1 / Complex.I : ℂ) • LogM ((RelativeAverage.trans (moveC V B) y h x *
    (RelativeAverage.trans V y h x)⁻¹ : GLN) : Mat)) 0

open Classical in
/-- **`eq:unit-gauge-fixing`**: `𝐆^{(2)}(B) = Σ_{y ∈ Γ_{n+1}} Σ_{x ∈ B¹(y) \ {y}} tr B̃(y, x)²`. -/
def G2 (S : SeqDom) (n : ℕ) (V : Config N (nn (hS S) S.mT S.k n)) (B : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  ∑ y ∈ Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) => levelPoint S (n + 1) y ∈ S.Γ (n + 1)),
    ∑ x ∈ Finset.univ.filter (fun x : Pts (hS S) => offP (hS S) x ≠ 0),
      ntr (Btil V (up (hS S) S.mT S.k n y) (hS S) x B * Btil V (up (hS S) S.mT S.k n y) (hS S) x B)

/-- `(QG₁Q^*)^{-1} - 𝖺` on the functions on the bonds of the layers of the old sequence, with the operators of
`thm:landau-operators` on the Dirichlet domain `Ω_D` (`𝖺 = 1`): `(QG₁Q^*)^{-1}` is the inverse of the layer kernel
`QG₁Q^*` on the bonds of the layers in `Ω_D`, extended by zero. -/
def firstOp (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) : Module.End ℂ (LBond (oldSeq S n) → Mat) :=
  WalkLocal.retainedLayerInverseL (S := oldSeq S n) hG ΩD U (WalkLocal.dirichletG1 (S := oldSeq S n) hG ΩD U J) -
    ConcretePairing.mulW (fun c : LBond (oldSeq S n) => (((c.ac : ℝ) : ℂ) ^ 2)⁻¹)

/-- **`eq:unit-form`**: `⟨B, Δ^{(n)}B⟩ = ⟨B, ((QG₁Q^*)^{-1} - 𝖺)B⟩ - 2⟨H₁hC̃^{(2)}(B), 𝐉⟩ + 𝐆^{(2)}(B)` at the pair
`(𝐔, 𝐉)` of the old sequence on the Dirichlet domain `Ω_D` and the setting `σ` of the unit lattice, `B` being
regarded as the function on the bonds of the layers of the old sequence which is `a_n^{-1}B` on `𝖻(𝒪)`. -/
def unitForm (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (B : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  pairLB (oldSeq S n) N (embB S n B) (firstOp hG S n ΩD U J (embB S n B)) -
    2 * ConcretePairing.pairForm1 (PairConcrete.aC (oldSeq S n))
      (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U J (embB S n (σ.hmap fun c => σ.Ct2 B c))) J +
    G2 S n σ.Vref B

end Form

/-! ### (U2) `eq:unit-first-term` at the operators of `thm:landau-operators` -/

section FirstTerm

open CompressedInverse SequenceOperators ConcretePairing

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- **The layer equation in the pairing**: with `L` the retained layer inverse of `QFQ^*`,
`⟨Lν, QFQ^*Lη⟩ = ⟨Lν, η⟩`, since `Lν` vanishes off the retained bonds and has values in `𝔤^c`, and the compressions of
`QFQ^*Lη` and `η` agree at the retained bonds. -/
theorem layer_pair (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ (Form1 N (SequenceAverages.N0 S)))
    (hU : IsUnit (kerLin (ι := BlockFormDirichlet.retainedLayerBonds S ΩD) (V := lieCE hG)
      (WalkLocal.retainedLayerGreenKernel hG U F (ΩD := ΩD)))) (ν η : LBond S → Mat) :
    pairLB S N (WalkLocal.retainedLayerInverseL hG ΩD U F ν)
        (Qseq S (fun _ => True) logM U (F (QseqStar S (fun _ => True) logM U
          (WalkLocal.retainedLayerInverseL hG ΩD U F η)))) =
      pairLB S N (WalkLocal.retainedLayerInverseL hG ΩD U F ν) η := by
  classical
  set L := WalkLocal.retainedLayerInverseL hG ΩD U F with hLdef
  simp only [pairLB, CriticalConcrete.pairF, wpair_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c ∈ BlockFormDirichlet.retainedLayerBonds S ΩD
  · have hLie : L ν c ∈ G.lieC := by
      rw [hLdef, WalkLocal.retainedLayerInverseL_apply]
      simp only [BlockFormDirichlet.extendLayerData, dif_pos hc]
      exact WalkLocal.retainedLayerUnscale_mem hG _ _
    have h := WalkLocal.retainedLayerGreenSolve_projected hG U F
      (fun q : BlockFormDirichlet.retainedLayerBonds S ΩD => η q.val) hU ⟨c, hc⟩
    have he : L η = BlockFormDirichlet.extendLayerData S (WalkLocal.retainedLayerGreenSolve hG U F
        (fun q : BlockFormDirichlet.retainedLayerBonds S ΩD => η q.val)) :=
      funext (WalkLocal.retainedLayerInverseL_apply hG ΩD U F η)
    rw [← he] at h
    congr 1
    calc _ = ntr (piProj hG (L ν c) * Qseq S (fun _ => True) logM U
            (F (QseqStar S (fun _ => True) logM U (L η))) c) := by
          rw [RelativeAverage.piProj_self hG hLie]
      _ = ntr (L ν c * piProj hG (Qseq S (fun _ => True) logM U
            (F (QseqStar S (fun _ => True) logM U (L η))) c)) := CriticalSequence.ntr_proj_symm hG _ _
      _ = ntr (L ν c * piProj hG (η c)) := by rw [h]
      _ = ntr (L ν c * η c) := by
        rw [← CriticalSequence.ntr_proj_symm, RelativeAverage.piProj_self hG hLie]
  · have hzero : L ν c = 0 := by
      rw [hLdef, WalkLocal.retainedLayerInverseL_apply]
      exact BlockFormDirichlet.extendLayerData_zero _ _ hc
    simp [hzero]

/-- **`eq:unit-first-term`, the first identity**: at the operators of `thm:landau-operators` on `Ω_D`,
`⟨μ, (QG₁Q^*)^{-1}μ⟩ = ⟨H₁μ, (Δ_𝖺 - Δ'_π - Δ^{(2)}_π)H₁μ⟩` for every function `μ` on the bonds of the layers, where
`G₁` and the inverse of the layer kernel exist. -/
theorem unit_first_term (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) (J : Form1 N (SequenceAverages.N0 S))
    (hK : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (WalkLocal.dirichletG1Operator hG ΩD U J)))
    (hL : IsUnit (kerLin (ι := BlockFormDirichlet.retainedLayerBonds S ΩD) (V := lieCE hG)
      (WalkLocal.retainedLayerGreenKernel hG U (WalkLocal.dirichletG1 hG ΩD U J) (ΩD := ΩD))))
    (μ : LBond S → Mat) :
    pairLB S N μ (WalkLocal.retainedLayerInverseL hG ΩD U (WalkLocal.dirichletG1 hG ΩD U J) μ) =
      pairForm1 (PairConcrete.aC S) (WalkLocal.dirichletH1 hG ΩD U J μ)
        (WalkLocal.dirichletG1Operator hG ΩD U J (WalkLocal.dirichletH1 hG ΩD U J μ)) := by
  set F := WalkLocal.dirichletG1 hG ΩD U J with hF
  set T := WalkLocal.dirichletG1Operator hG ΩD U J with hT
  set P := piF1 hG (S.ef ⁻¹' ΩD) with hP
  set Lμ := WalkLocal.retainedLayerInverseL hG ΩD U F μ with hLμ
  set x := QseqStar S (fun _ => True) logM U Lμ with hx
  have hH : WalkLocal.dirichletH1 hG ΩD U J μ = F x := rfl
  have hFP : P (F x) = F x := P_cinv (piF1_idem hG _) x
  have hTF : P (T (F x)) = P x := P_T_cinv (piF1_idem hG _) hK x
  rw [hH]
  symm
  calc pairForm1 (PairConcrete.aC S) (F x) (T (F x)) = pairForm1 (PairConcrete.aC S) (P (F x)) (T (F x)) := by
        rw [hFP]
    _ = pairForm1 (PairConcrete.aC S) (F x) (P (T (F x))) := CriticalSequence.piF1_symm hG _ _ _ _
    _ = pairForm1 (PairConcrete.aC S) (F x) (P x) := by rw [hTF]
    _ = pairForm1 (PairConcrete.aC S) (P (F x)) x := (CriticalSequence.piF1_symm hG _ _ _ _).symm
    _ = pairForm1 (PairConcrete.aC S) x (F x) := by rw [hFP, pairForm1_symm]
    _ = pairLB S N Lμ (Qseq S (fun _ => True) logM U (F x)) := QseqStar_spec S _ _ _ _ _
    _ = pairLB S N Lμ μ := layer_pair hG S ΩD U F hL μ μ
    _ = pairLB S N μ Lμ := pairLB_symm S N _ _

end FirstTerm

/-! ### (U2) The trivial pair -/

section Trivial

open SequenceOperators CompressedInverse
open scoped Matrix

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- The operators of `thm:landau-operators` exist at the trivial pair. -/
theorem trivial_landau {L M₁ R₁ : ℕ} {ϱb ā₀ cPair c₄ cRS cDiv : ℝ}
    (hT : WalkLocal.RetainedLandauOperatorsLargeTorusTheorem hG L M₁ R₁ ϱb ā₀ cPair c₄ cRS cDiv)
    (S : SeqDom) (hL : S.L = L) (hM : M₁ ≤ S.L ^ S.mM) (hR : R₁ ≤ S.R)
    (hϱ : ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (ΩD : Set (Tor (ellT S.L S.mT))) (hW : S.IsWide ΩD)
    (hD : ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), WalkBridge.GridDirichlet S hM hR ΩD) :
    WalkLocal.RetainedPropagatorInvertible hG ΩD (RelativeAverage.oneC (N := N)) ∧
      IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD))
        (WalkLocal.dirichletG1Operator hG ΩD (RelativeAverage.oneC (N := N)) 0)) ∧
      IsUnit (kerLin (ι := BlockFormDirichlet.retainedLayerBonds S ΩD) (V := lieCE hG)
        (WalkLocal.retainedLayerGreenKernel hG RelativeAverage.oneC
          (WalkLocal.dirichletG1 hG ΩD (RelativeAverage.oneC (N := N)) 0) (ΩD := ΩD))) := by
  obtain ⟨a₂, δ, B, ha₂, hδ, hB, -, -, -, -, -, -, Bβ, Bmix, -, hall⟩ := hT
  have hcov : WalkLocal.RegCovFieldOn S Set.univ (RelativeAverage.oneC (N := N)) 0 0 :=
    ⟨fun _ _ _ _ _ _ => by simp, fun _ _ _ _ _ _ _ _ _ _ => by simp [Ad]⟩
  have h := hall S hL hM hR hϱ h10 ΩD hW hD RelativeAverage.oneC 0 le_rfl (fun _ _ => G.carrier.one_mem)
    (RetainedGauge.regWide_oneC S G 0 le_rfl) 0 0 0 0 le_rfl le_rfl hcov
    (fun _ _ => GaugeGroup.lie_subset_lieC G.zero_mem_lie) (fun _ _ => GaugeGroup.lie_subset_lieC G.zero_mem_lie)
    (fun _ _ => by simp) (by simpa using ha₂.le)
  have hV : AverageHolo.moveC (RelativeAverage.oneC (N := N))
      (SFBounds.truncD S (S.ef ⁻¹' ΩD) (0 : Form1 N (SequenceAverages.N0 S))) = RelativeAverage.oneC := by
    have : SFBounds.truncD S (S.ef ⁻¹' ΩD) (0 : Form1 N (SequenceAverages.N0 S)) = 0 := by
      funext μ x; simp [SFBounds.truncD]
    rw [this, RelativeAverage.moveC_zero]
  simp only [WalkLocal.RetainedLandauOperatorsAt, hV] at h
  exact ⟨h.1.1, h.1.2.2.1, h.1.2.2.2.2.1⟩

/-- `Δ'_π = 0` at `𝐉 = 0`. -/
theorem dirichletDeltaPi_zero (S : SeqDom) (d : PairConcrete.Data S N) (hJ : d.J = 0) :
    PairConcrete.dirichletDeltaPi S hG d = 0 := by
  refine LinearMap.ext fun A => ?_
  have h := PairConcrete.deltaPiCurrentL_apply S d (PairConcrete.dirichletGaugeFunction S hG d) A 0
  rw [map_zero] at h
  have hd : ({d with J := 0} : PairConcrete.Data S N) = d := by cases d; simp only at hJ; rw [hJ]
  rw [hd] at h
  exact h.symm

/-- `Δ^{(2)} = 0` at `𝐉 = 0`. -/
theorem dirichletDelta2_zero (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) :
    WalkLocal.dirichletDelta2 hG ΩD U 0 = 0 := by
  have h0 : WalkLocal.dirichletHpiTransposeCurrent hG ΩD U 0 = 0 := by
    simp [WalkLocal.dirichletHpiTransposeCurrent]
  have hX : (PairConcrete.C2 S (fun _ => True) logM U).compr₂
      ((2 : ℂ) • SequenceIndex.pairLB S N (WalkLocal.dirichletHpiTransposeCurrent hG ΩD U 0)) = 0 := by
    ext A B; simp [h0]
  simp only [WalkLocal.dirichletDelta2, hX, PairConcrete.symOp]
  ext A; simp

/-- `Δ^{(2)}_π = 0` at `𝐉 = 0`. -/
theorem dirichletDelta2pi_zero (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) :
    WalkLocal.dirichletDelta2pi hG ΩD U 0 = 0 := by
  simp [WalkLocal.dirichletDelta2pi, dirichletDelta2_zero hG S ΩD U]

/-- At `𝐉 = 0` the operator of `G₁` is `Δ_𝖺`. -/
theorem dirichletG1Operator_zero (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) :
    WalkLocal.dirichletG1Operator hG ΩD U 0 =
      SFBounds.DeltaAD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD) (PairConcrete.aC_ne S) := by
  simp only [WalkLocal.dirichletG1Operator, dirichletDeltaPi_zero hG S ⟨fun _ => True, logM, U, 0, 1, S.ef ⁻¹' ΩD⟩ rfl,
    dirichletDelta2pi_zero hG S ΩD U, add_zero, sub_zero]

/-! ### Reality at the trivial pair -/

include hG in
omit [NeZero N] in
lemma sum_mem_lie {ι : Type*} (s : Finset ι) {f : ι → Matrix (Fin N) (Fin N) ℂ} (hf : ∀ i ∈ s, f i ∈ G.lie) :
    ∑ i ∈ s, f i ∈ G.lie :=
  Finset.sum_induction f (· ∈ G.lie) (fun a b ha hb => hG.add_mem _ ha _ hb) G.zero_mem_lie hf

omit [NeZero N] in
lemma bondL_mem_lie {n : ℕ} [NeZero n] (b : Bond n) {B : Fin 4 → Site n → Matrix (Fin N) (Fin N) ℂ}
    (hB : ∀ μ z, B μ z ∈ G.lie) : RelativeAverage.bondL b B ∈ G.lie := by
  unfold RelativeAverage.bondL
  split_ifs
  · exact hB _ _
  · simpa using G.neg_mem_lie (hB _ _)

include hG in
omit [NeZero N] in
lemma BsumL_mem_lie {n : ℕ} [NeZero n] (γ : List (Bond n)) {B : Fin 4 → Site n → Matrix (Fin N) (Fin N) ℂ}
    (hB : ∀ μ z, B μ z ∈ G.lie) : RelativeAverage.BsumL γ B ∈ G.lie := by
  induction γ with
  | nil => simpa [RelativeAverage.BsumL] using G.zero_mem_lie
  | cons b γ ih =>
    rw [RelativeAverage.BsumL_cons, ContinuousLinearMap.add_apply]
    exact hG.add_mem _ (bondL_mem_lie b hB) _ ih

include hG in
omit [NeZero N] in
/-- `Q(id)` preserves the values in `𝔤`. -/
lemma Qlin_oneC_mem_lie {n : ℕ} [NeZero n] (y : Site n) (μ : Fin 4) (h : ℕ)
    {B : Fin 4 → Site n → Matrix (Fin N) (Fin N) ℂ} (hB : ∀ μ z, B μ z ∈ G.lie) :
    RelativeAverage.Qlin RelativeAverage.oneC y μ h B ∈ G.lie := by
  have hL : (((2 * h + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e : RelativeAverage.Qlin RelativeAverage.oneC y μ h B =
      ((((2 * h + 1 : ℕ) : ℝ))⁻¹ : ℝ) • RelativeAverage.TsumL y μ h B := by
    have h1 := congrArg (fun F : (Fin 4 → Site n → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Matrix (Fin N) (Fin N) ℂ =>
      (((2 * h + 1 : ℕ) : ℂ))⁻¹ • F B) (RelativeAverage.Qlin_oneC (N := N) y μ h)
    simp only [ContinuousLinearMap.smul_apply, smul_smul, inv_mul_cancel₀ hL, one_smul] at h1
    rw [h1, ← Complex.coe_smul]; push_cast; rfl
  rw [e]
  refine G.smul_mem_lie ?_ _
  simp only [RelativeAverage.TsumL, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply]
  have e2 : ((((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹ : ℂ) = (((((2 * h + 1 : ℕ) : ℝ) ^ 4)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [e2]
  exact G.smul_mem_lie (sum_mem_lie hG _ fun x _ => BsumL_mem_lie hG _ hB) _

include hG in
omit [NeZero N] in
/-- `Q_j(id)` preserves the values in `𝔤`. -/
lemma Qcomp_oneC_mem_lie (h m k : ℕ) {B : Form1 N (MultiscaleAverages.nn h m k 0)} (hB : ∀ μ z, B μ z ∈ G.lie) :
    ∀ j μ z, MultiscaleAverages.Qcomp h m k (fun _ => True) logM RelativeAverage.oneC j B μ z ∈ G.lie
  | 0, μ, z => hB μ z
  | j + 1, μ, z => by
    rw [MultiscaleAverages.Qcomp_succ, LinearMap.comp_apply, MultiscaleAverages.Qstep_apply,
      LevelsBridge.mpow_oneC]
    exact Qlin_oneC_mem_lie hG _ _ _ (Qcomp_oneC_mem_lie h m k hB j)

include hG in
omit [NeZero N] in
/-- `Q(id)` on the layers preserves the values in `𝔤`. -/
lemma Qseq_oneC_mem_lie (S : SeqDom) {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ μ z, A μ z ∈ G.lie)
    (c : SequenceIndex.LBond S) : Qseq S (fun _ => True) logM RelativeAverage.oneC A c ∈ G.lie :=
  Qcomp_oneC_mem_lie hG _ _ _ hA _ _ _

omit [NeZero N] in
lemma wpair_herm_im {ι : Type*} [Fintype ι] (r : ι → ℝ) (u v : ι → Matrix (Fin N) (Fin N) ℂ)
    (hu : ∀ i, (u i)ᴴ = u i) (hv : ∀ i, (v i)ᴴ = v i) : (ConcretePairing.wpair (fun i => (r i : ℂ)) u v).im = 0 := by
  simp only [ConcretePairing.wpair_apply, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    fun i => SFBounds.ntr_herm_im (hu i) (hv i), mul_zero, zero_mul, add_zero, Finset.sum_const_zero]

omit [NeZero N] in
lemma Dfw_oneC_herm {n : ℕ} [NeZero n] (r : ℝ) (μ : Fin 4) {f : Site n → Matrix (Fin N) (Fin N) ℂ}
    (hf : ∀ x, (f x)ᴴ = f x) (x : Site n) :
    (Dfw (r : ℂ) RelativeAverage.oneC μ f x)ᴴ = Dfw (r : ℂ) RelativeAverage.oneC μ f x := by
  simp [Dfw, RelativeAverage.oneC, Ad, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hf, Complex.conj_ofReal]

omit [NeZero N] in
lemma Dbw_oneC_herm {n : ℕ} [NeZero n] (r : ℝ) (μ : Fin 4) {f : Site n → Matrix (Fin N) (Fin N) ℂ}
    (hf : ∀ x, (f x)ᴴ = f x) (x : Site n) :
    (Dbw (r : ℂ) RelativeAverage.oneC μ f x)ᴴ = Dbw (r : ℂ) RelativeAverage.oneC μ f x := by
  have hv : (RelativeAverage.oneC (N := N) (n := n)).val ⟨x, μ, false⟩ = 1 := by
    simp [Config.val, RelativeAverage.oneC]
  simp [Dbw, hv, Ad, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hf, Complex.conj_ofReal]

omit [NeZero N] in
/-- At `id` the curvature part `Δ'` of the Hessian vanishes. -/
lemma hessBil_oneC {n : ℕ} [NeZero n] (a : ℂ) (A B : Form1 N n) : hessBil a A B RelativeAverage.oneC = 0 := by
  have hp : ∀ μ ν x, plaq (RelativeAverage.oneC (N := N) (n := n)) μ ν x = 1 := LevelsBridge.plaq_oneC
  have h2 : ((1 / 2 : ℂ) • ((1 : Matrix (Fin N) (Fin N) ℂ) + 1) - 1) = 0 := by
    rw [smul_add, ← add_smul]; norm_num
  simp only [hessBil, hessTermBil, hp, reW, imW, inv_one, Units.val_one, h2, sub_self, smul_zero, mul_zero,
    ntr, Matrix.trace_zero, zero_mul, add_zero, ite_self, Finset.sum_const_zero]

/-- `Δ(id) = D^*D`. -/
lemma hessLin_oneC {n : ℕ} [NeZero n] {a : ℂ} (ha : a ≠ 0) (A : Form1 N n) :
    hessLin a hG ha RelativeAverage.oneC A = Ds2 a RelativeAverage.oneC (D1 a RelativeAverage.oneC A) := by
  have h0 : hessOp' a hG RelativeAverage.oneC A = 0 := by
    funext μ x
    have hL : hessBilL a A (RelativeAverage.oneC (N := N) (n := n)) = 0 :=
      LinearMap.ext fun B => hessBil_oneC a A B
    simp [hessOp', hL]
  change hessOp a hG RelativeAverage.oneC A = _
  rw [hessOp, h0, add_zero]

/-- `⟨A, Δ(id)A'⟩ = ⟨DA, DA'⟩`. -/
lemma pair_hessLin_oneC {n : ℕ} [NeZero n] {a : ℂ} (ha : a ≠ 0) (A A' : Form1 N n) :
    ConcretePairing.pairForm1 a A (hessLin a hG ha RelativeAverage.oneC A') =
      pair2 a (D1 a RelativeAverage.oneC A) (D1 a RelativeAverage.oneC A') := by
  rw [hessLin_oneC hG ha, ConcretePairing.pairForm1_apply, pair2_D1]
  intro μ ν _
  funext x
  simp only [D1]
  abel

omit [NeZero N] in
/-- The transports of the scalar averages at `id` are `id`. -/
lemma Wf_oneC (S : SeqDom) (y x : Site (SequenceAverages.N0 S)) :
    SFBounds.Wf S (RelativeAverage.oneC (N := N)) y x = 1 := by
  unfold SFBounds.Wf
  split_ifs with hy
  · unfold SFBounds.Wlev
    have hM : (fun l => MultiscaleAverages.Mpow (SequenceAverages.hS S) S.mT S.k (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) RelativeAverage.oneC l) = fun _ => RelativeAverage.oneC :=
      funext fun l => LevelsBridge.mpow_oneC _ _ _ l
    rw [hM]
    have hW : ∀ (base : ∀ l, Site (MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)) (l : ℕ)
        (y : Fin 4 → ℤ) (p : Fin l → BlockPaths.Pts (SequenceAverages.hS S)),
        RelativeAverage.WB (SequenceAverages.hS S) (MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k) base
          (fun _ => RelativeAverage.oneC (N := N)) l y p = 1 := by
      intro base l
      induction l with
      | zero => intro y p; rfl
      | succ l ih =>
        intro y p
        simp only [RelativeAverage.WB, ih, mul_one]
        exact RelativeAverage.trans_oneC _ _ _
    exact hW _ _ _ _
  · rfl

/-- `R` of the old sequence at `id` preserves hermitian fields. -/
lemma RsD_oneC_herm (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT)))
    (hInv : WalkLocal.RetainedPropagatorInvertible hG ΩD (RelativeAverage.oneC (N := N)))
    (v : Form0 N (SequenceAverages.N0 S)) (hv : ∀ x, (v x)ᴴ = v x) (x : Site (SequenceAverages.N0 S)) :
    (SFBounds.RsD S hG (fun _ => True) logM RelativeAverage.oneC 1 (S.ef ⁻¹' ΩD) v x)ᴴ =
      SFBounds.RsD S hG (fun _ => True) logM RelativeAverage.oneC 1 (S.ef ⁻¹' ΩD) v x := by
  let d : PairConcrete.Data S N := ⟨fun _ => True, logM, RelativeAverage.oneC, 0, 1, S.ef ⁻¹' ΩD⟩
  have hU : d.U.IsGaugeField := fun _ _ => by simp [d, RelativeAverage.oneC]
  have hW : ∀ y ∈ SmallFieldBlocks.detB S.toDomSeq, ∀ x ∈ SmallFieldBlocks.Blk S.toDomSeq ((S.toDomSeq).sc y) y,
      (SFBounds.Wf S d.U y x : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun y _ x _ => by
    simp only [d, Wf_oneC]; exact one_mem _
  exact BlockFormDirichlet.RsD_hermitian_of_scalar_averages S hG d hU hInv.1 hInv.2.1
    (BlockFormDirichlet.Qpseq_commutes_of_unitary_transports S d rfl rfl hW)
    (BlockFormDirichlet.QpseqStar_commutes_of_unitary_transports S d rfl rfl hW) v hv x

omit [NeZero N] in
lemma D1_oneC_herm {n : ℕ} [NeZero n] (r : ℝ) {A : Form1 N n} (hA : ∀ μ x, (A μ x)ᴴ = A μ x) (μ ν : Fin 4)
    (x : Site n) : (D1 (r : ℂ) RelativeAverage.oneC A μ ν x)ᴴ = D1 (r : ℂ) RelativeAverage.oneC A μ ν x := by
  simp only [D1, Matrix.conjTranspose_sub, Dfw_oneC_herm r _ (hA _)]

omit [NeZero N] in
lemma Ds1_oneC_herm {n : ℕ} [NeZero n] (r : ℝ) {A : Form1 N n} (hA : ∀ μ x, (A μ x)ᴴ = A μ x) (x : Site n) :
    (Ds1 (r : ℂ) RelativeAverage.oneC A x)ᴴ = Ds1 (r : ℂ) RelativeAverage.oneC A x := by
  simp only [Ds1, Matrix.conjTranspose_sum, Dbw_oneC_herm r _ (hA _)]

omit [NeZero N] in
lemma pair2_real_herm_im {n : ℕ} [NeZero n] (r : ℝ) {F F' : Form2 N n} (hF : ∀ μ ν x, (F μ ν x)ᴴ = F μ ν x)
    (hF' : ∀ μ ν x, (F' μ ν x)ᴴ = F' μ ν x) : (pair2 (r : ℂ) F F').im = 0 := by
  unfold pair2 pair0
  simp only [Complex.im_sum]
  refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
  split_ifs
  · simp only [Complex.im_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [← Complex.ofReal_pow, Complex.im_ofReal_mul, SFBounds.ntr_herm_im (hF μ ν x) (hF' μ ν x), mul_zero]
  · rfl

/-- **`⟨u, Δ_𝖺v⟩` is real at the trivial pair** for `u`, `v` with values in `𝔤`. -/
theorem DeltaAD_oneC_pair_im (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT)))
    (hInv : WalkLocal.RetainedPropagatorInvertible hG ΩD (RelativeAverage.oneC (N := N)))
    (u v : Form1 N (SequenceAverages.N0 S)) (hu : ∀ μ x, u μ x ∈ G.lie) (hv : ∀ μ x, v μ x ∈ G.lie) :
    (ConcretePairing.pairForm1 (PairConcrete.aC S) u
      (SFBounds.DeltaAD S hG (fun _ => True) logM RelativeAverage.oneC 1 (S.ef ⁻¹' ΩD) (PairConcrete.aC_ne S) v)).im
      = 0 := by
  have huH : ∀ μ x, (u μ x)ᴴ = u μ x := fun μ x => (hu μ x).1
  have hvH : ∀ μ x, (v μ x)ᴴ = v μ x := fun μ x => (hv μ x).1
  simp only [SFBounds.DeltaAD, LinearMap.add_apply, map_add, Complex.add_im]
  have h1 := pair_hessLin_oneC hG (PairConcrete.aC_ne S) u v
  have h2 := SequenceOperators.D0L_transpose (PairConcrete.aC S) RelativeAverage.oneC
    (SFBounds.RsD S hG (fun _ => True) logM RelativeAverage.oneC 1 (S.ef ⁻¹' ΩD)
      (SequenceOperators.Ds1L (PairConcrete.aC S) RelativeAverage.oneC v)) u
  rw [ConcretePairing.pairForm1_symm] at h2
  have h3 := QseqStar_spec S (fun _ => True) logM RelativeAverage.oneC
    (ConcretePairing.mulW (fun c : SequenceIndex.LBond S => (1 : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹)
      (Qseq S (fun _ => True) logM RelativeAverage.oneC v)) u
  rw [ConcretePairing.pairForm1_symm] at h3
  simp only [LinearMap.comp_apply, SequenceAverages.constraintOp]
  rw [h1, h2]
  change _ + (ConcretePairing.pairForm1 (PairConcrete.aC S) u (QseqStar S (fun _ => True) logM RelativeAverage.oneC
    (ConcretePairing.mulW (fun c : SequenceIndex.LBond S => (1 : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹)
      (Qseq S (fun _ => True) logM RelativeAverage.oneC v)))).im = 0
  rw [h3]
  have hQu := fun c => (Qseq_oneC_mem_lie hG S hu c).1
  have hQv := fun c => (Qseq_oneC_mem_lie hG S hv c).1
  have t1 : (pair2 (PairConcrete.aC S) (D1 (PairConcrete.aC S) RelativeAverage.oneC u)
      (D1 (PairConcrete.aC S) RelativeAverage.oneC v)).im = 0 :=
    pair2_real_herm_im _ (D1_oneC_herm _ huH) (D1_oneC_herm _ hvH)
  have t2 : (SequenceOperators.pairForm0 (PairConcrete.aC S)
      (SFBounds.RsD S hG (fun _ => True) logM RelativeAverage.oneC 1 (S.ef ⁻¹' ΩD)
        (SequenceOperators.Ds1L (PairConcrete.aC S) RelativeAverage.oneC v))
      (SequenceOperators.Ds1L (PairConcrete.aC S) RelativeAverage.oneC u)).im = 0 := by
    have e : SequenceOperators.pairForm0 (N := N) (n := SequenceAverages.N0 S) (PairConcrete.aC S) =
        ConcretePairing.wpair (fun _ => (((SequenceAverages.a0 S) ^ 4 : ℝ) : ℂ)) := by
      rw [SequenceOperators.pairForm0]; congr 1; funext; push_cast; rfl
    rw [e]
    exact wpair_herm_im _ _ _ (RsD_oneC_herm hG S ΩD hInv _ (Ds1_oneC_herm _ hvH))
      (Ds1_oneC_herm _ huH)
  have t3 : (SequenceIndex.pairLB S N (ConcretePairing.mulW
      (fun c : SequenceIndex.LBond S => (1 : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹)
      (Qseq S (fun _ => True) logM RelativeAverage.oneC v)) (Qseq S (fun _ => True) logM RelativeAverage.oneC u)).im
      = 0 := by
    change (ConcretePairing.wpair (fun c : SequenceIndex.LBond S => ((c.ac ^ 4 : ℝ) : ℂ)) _ _).im = 0
    refine wpair_herm_im _ _ _ (fun c => ?_) hQu
    change ((1 * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) • Qseq S (fun _ => True) logM RelativeAverage.oneC v c)ᴴ = _
    rw [Matrix.conjTranspose_smul, hQv c]
    congr 1
    simp [Complex.conj_ofReal]
  rw [t1, t2, t3]; norm_num

omit [NeZero N] in
/-- The real and imaginary parts are unique: `X + iY = Z` with `X`, `Y`, `Z` hermitian forces `Y = 0`. -/
lemma herm_im_zero {X Y Z : Matrix (Fin N) (Fin N) ℂ} (hX : Xᴴ = X) (hY : Yᴴ = Y) (hZ : Zᴴ = Z)
    (h : X + Complex.I • Y = Z) : Y = 0 := by
  have h' := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hX, hY, hZ, Complex.star_def, Complex.conj_I] at h'
  have h2 : (2 * Complex.I) • Y = 0 := by
    have := congrArg₂ (· - ·) h h'
    simp only [sub_self] at this
    rw [← this, mul_smul, two_smul]; simp only [neg_smul]; abel
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  · exact h3

lemma piF1_mem_lie {n : ℕ} [NeZero n] (D : Set (Site n)) {v : Form1 N n} (hv : ∀ i z, v i z ∈ G.lie) :
    ∀ i z, piF1 hG D v i z ∈ G.lie := by
  intro i z
  by_cases hz : z ∈ bondsOf D i
  · simpa [piF1, Set.indicator_apply, hz, RelativeAverage.piProj_self hG (GaugeGroup.lie_subset_lieC (hv i z))]
      using hv i z
  · simpa [piF1, Set.indicator_apply, hz] using G.zero_mem_lie

/-- At the trivial pair `G₁` is `G` of the old sequence. -/
lemma dirichletG1_oneC (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) :
    WalkLocal.dirichletG1 hG ΩD (RelativeAverage.oneC (N := N)) 0 =
      SFBounds.GsD S hG (fun _ => True) logM RelativeAverage.oneC 1 (S.ef ⁻¹' ΩD) (PairConcrete.aC_ne S) := by
  rw [WalkLocal.dirichletG1, dirichletG1Operator_zero]; rfl

/-- **`G₁` at the trivial pair preserves the values in `𝔤`.** -/
theorem G1_oneC_mem_lie (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT)))
    (hInv : WalkLocal.RetainedPropagatorInvertible hG ΩD (RelativeAverage.oneC (N := N)))
    {f : Form1 N (SequenceAverages.N0 S)} (hf : ∀ i z, f i z ∈ G.lie) :
    ∀ i z, WalkLocal.dirichletG1 hG ΩD (RelativeAverage.oneC (N := N)) 0 f i z ∈ G.lie := by
  let d : PairConcrete.Data S N := ⟨fun _ => True, logM, RelativeAverage.oneC, 0, 1, S.ef ⁻¹' ΩD⟩
  rw [dirichletG1_oneC hG S ΩD]
  have hP : SFBounds.GsD S hG (fun _ => True) logM RelativeAverage.oneC 1 (S.ef ⁻¹' ΩD) (PairConcrete.aC_ne S)
      (piF1 hG (S.ef ⁻¹' ΩD) f) =
      SFBounds.GsD S hG (fun _ => True) logM RelativeAverage.oneC 1 (S.ef ⁻¹' ΩD) (PairConcrete.aC_ne S) f :=
    cinv_P (piF1_idem hG _) f
  rw [← hP]
  exact BlockFormDirichlet.GsD_mem_lie_of_pair_real S hG d hInv.2.2
    (fun u v _ _ hu hv => DeltaAD_oneC_pair_im hG S ΩD hInv u v hu hv) _ (piF1_idem hG _ f)
    (piF1_mem_lie hG _ hf)

/-- **`QG₁Q^*` at the trivial pair preserves the values in `𝔤`.** -/
theorem Y_oneC_mem_lie (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT)))
    (hInv : WalkLocal.RetainedPropagatorInvertible hG ΩD (RelativeAverage.oneC (N := N)))
    {w : SequenceIndex.LBond S → Matrix (Fin N) (Fin N) ℂ} (hw : ∀ c, w c ∈ G.lie) (c : SequenceIndex.LBond S) :
    Qseq S (fun _ => True) logM RelativeAverage.oneC (WalkLocal.dirichletG1 hG ΩD (RelativeAverage.oneC (N := N)) 0
      (QseqStar S (fun _ => True) logM RelativeAverage.oneC w)) c ∈ G.lie := by
  let d : PairConcrete.Data S N := ⟨fun _ => True, logM, RelativeAverage.oneC, 0, 1, S.ef ⁻¹' ΩD⟩
  have hP : WalkLocal.dirichletG1 hG ΩD (RelativeAverage.oneC (N := N)) 0
      (piF1 hG (S.ef ⁻¹' ΩD) (QseqStar S (fun _ => True) logM RelativeAverage.oneC w)) =
      WalkLocal.dirichletG1 hG ΩD (RelativeAverage.oneC (N := N)) 0
        (QseqStar S (fun _ => True) logM RelativeAverage.oneC w) := cinv_P (piF1_idem hG _) _
  rw [← hP]
  refine Qseq_oneC_mem_lie hG S (G1_oneC_mem_lie hG S ΩD hInv ?_) c
  exact BlockFormDirichlet.compressed_transpose_mem_lie S hG d
    (fun v _ hv c => Qseq_oneC_mem_lie hG S hv c) w hw

/-- **The layer inverse `(QG₁Q^*)^{-1}` at the trivial pair preserves the values in `𝔤`.** -/
theorem L_oneC_mem_lie (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT)))
    (hInv : WalkLocal.RetainedPropagatorInvertible hG ΩD (RelativeAverage.oneC (N := N)))
    (hL : IsUnit (kerLin (ι := BlockFormDirichlet.retainedLayerBonds S ΩD) (V := lieCE hG)
      (WalkLocal.retainedLayerGreenKernel hG RelativeAverage.oneC
        (WalkLocal.dirichletG1 hG ΩD (RelativeAverage.oneC (N := N)) 0) (ΩD := ΩD))))
    {μ : SequenceIndex.LBond S → Matrix (Fin N) (Fin N) ℂ} (hμ : ∀ c, μ c ∈ G.lie) (c : SequenceIndex.LBond S) :
    WalkLocal.retainedLayerInverseL hG ΩD RelativeAverage.oneC
      (WalkLocal.dirichletG1 hG ΩD (RelativeAverage.oneC (N := N)) 0) μ c ∈ G.lie := by
  classical
  set F := WalkLocal.dirichletG1 hG ΩD (RelativeAverage.oneC (N := N)) 0 with hF
  set R := BlockFormDirichlet.retainedLayerBonds S ΩD with hR
  set x := WalkLocal.retainedLayerInverseL hG ΩD RelativeAverage.oneC F μ with hx
  set Y : (SequenceIndex.LBond S → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] (SequenceIndex.LBond S → Matrix (Fin N) (Fin N) ℂ) :=
    Qseq S (fun _ => True) logM RelativeAverage.oneC ∘ₗ F ∘ₗ QseqStar S (fun _ => True) logM RelativeAverage.oneC
    with hY
  have hx0 : ∀ c, c ∉ R → x c = 0 := fun c hc => by
    rw [hx, WalkLocal.retainedLayerInverseL_apply]; exact BlockFormDirichlet.extendLayerData_zero _ _ hc
  have hxC : ∀ c, x c ∈ G.lieC := fun c => by
    by_cases hc : c ∈ R
    · rw [hx, WalkLocal.retainedLayerInverseL_apply]
      have hc' : c ∈ BlockFormDirichlet.retainedLayerBonds S ΩD := hc
      simp only [BlockFormDirichlet.extendLayerData, dif_pos hc', WalkLocal.retainedLayerGreenSolve_apply]
      exact WalkLocal.retainedLayerUnscale_mem hG _ _
    · rw [hx0 c hc]; exact GaugeGroup.lie_subset_lieC G.zero_mem_lie
  choose u hu v hv he using hxC
  set u' : SequenceIndex.LBond S → Matrix (Fin N) (Fin N) ℂ := fun c => if c ∈ R then u c else 0 with hu'
  set v' : SequenceIndex.LBond S → Matrix (Fin N) (Fin N) ℂ := fun c => if c ∈ R then v c else 0 with hv'
  have hu'L : ∀ c, u' c ∈ G.lie := fun c => by
    simp only [hu']; split_ifs; exacts [hu c, G.zero_mem_lie]
  have hv'L : ∀ c, v' c ∈ G.lie := fun c => by
    simp only [hv']; split_ifs; exacts [hv c, G.zero_mem_lie]
  have hxuv : x = u' + Complex.I • v' := by
    funext c
    simp only [Pi.add_apply, Pi.smul_apply, hu', hv']
    split_ifs with hc
    · exact he c
    · rw [hx0 c hc]; simp
  -- the layer equation at the retained bonds
  have hlay : ∀ p : R, Y v' p.val = 0 := by
    intro p
    have h := WalkLocal.retainedLayerGreenSolve_projected hG RelativeAverage.oneC F
      (fun q : R => μ q.val) hL p
    have hex : x = BlockFormDirichlet.extendLayerData S (WalkLocal.retainedLayerGreenSolve hG RelativeAverage.oneC F
        (fun q : R => μ q.val)) := funext (WalkLocal.retainedLayerInverseL_apply hG ΩD RelativeAverage.oneC F μ)
    rw [← hex] at h
    change piProj hG (Y x p.val) = piProj hG (μ p.val) at h
    have hYu : Y u' p.val ∈ G.lie := Y_oneC_mem_lie hG S ΩD hInv hu'L p.val
    have hYv : Y v' p.val ∈ G.lie := Y_oneC_mem_lie hG S ΩD hInv hv'L p.val
    have hC : Y u' p.val + Complex.I • Y v' p.val ∈ G.lieC := ⟨_, hYu, _, hYv, rfl⟩
    rw [hxuv, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
      RelativeAverage.piProj_self hG hC,
      RelativeAverage.piProj_self hG (GaugeGroup.lie_subset_lieC (hμ p.val))] at h
    exact herm_im_zero hYu.1 hYv.1 (hμ p.val).1 h
  -- the imaginary part vanishes, by the invertibility of the layer kernel
  have hmem : ∀ p : R, flat ((((p.val.ac ^ 3 : ℝ)) : ℂ) • v' p.val) ∈ lieCE hG := fun p =>
    (mem_lieCE hG).mpr ((GaugeGroup.mem_lieCSubmodule hG).mp ((GaugeGroup.lieCSubmodule hG).smul_mem _
      ((GaugeGroup.mem_lieCSubmodule hG).mpr (GaugeGroup.lie_subset_lieC (hv'L p.val)))))
  set μv : L2 R (lieCE hG) := WithLp.toLp 2 fun p => ⟨_, hmem p⟩ with hμv
  have hun : ∀ p : R, WalkLocal.retainedLayerUnscale hG μv p = v' p.val := fun p => by
    have ha : p.val.ac ^ 3 ≠ 0 := pow_ne_zero _ p.val.ac_pos.ne'
    simp only [WalkLocal.retainedLayerUnscale, hμv, LinearEquiv.symm_apply_apply, smul_smul,
      ← Complex.ofReal_mul, inv_mul_cancel₀ ha, Complex.ofReal_one, one_smul]
  have hext : BlockFormDirichlet.extendLayerData S (WalkLocal.retainedLayerUnscale hG μv) = v' := by
    funext c
    by_cases hc : c ∈ R
    · have hc' : c ∈ BlockFormDirichlet.retainedLayerBonds S ΩD := hc
      simp only [BlockFormDirichlet.extendLayerData, dif_pos hc']
      exact hun ⟨c, hc⟩
    · have hc' : c ∉ BlockFormDirichlet.retainedLayerBonds S ΩD := hc
      simp only [BlockFormDirichlet.extendLayerData, dif_neg hc', hv', if_neg hc]
  have hK0 : kerLin (WalkLocal.retainedLayerGreenKernel hG RelativeAverage.oneC F (ΩD := ΩD)) μv = 0 := by
    ext1 p
    change (kerApply (WalkLocal.retainedLayerGreenKernel hG RelativeAverage.oneC F) μv).ofLp p = 0
    rw [WalkLocal.retainedLayerGreenKernel_apply, hext]
    change _ = (0 : lieCE hG)
    have : Y v' p.val = 0 := hlay p
    simp only [hY, LinearMap.comp_apply] at this
    rw [this, smul_zero, map_zero]
  have hμv0 : μv = 0 := (Module.End.isUnit_iff _).mp hL |>.1 (hK0.trans (map_zero _).symm)
  have hv0 : v' = 0 := by
    funext c
    by_cases hc : c ∈ R
    · rw [← hun ⟨c, hc⟩, hμv0]; simp [WalkLocal.retainedLayerUnscale]
    · simp [hv', hc]
  rw [hxuv, hv0, smul_zero, add_zero]
  exact hu'L c

/-- **`H₁` at the trivial pair preserves the values in `𝔤`.** -/
theorem H1_oneC_mem_lie (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT)))
    (hInv : WalkLocal.RetainedPropagatorInvertible hG ΩD (RelativeAverage.oneC (N := N)))
    (hL : IsUnit (kerLin (ι := BlockFormDirichlet.retainedLayerBonds S ΩD) (V := lieCE hG)
      (WalkLocal.retainedLayerGreenKernel hG RelativeAverage.oneC
        (WalkLocal.dirichletG1 hG ΩD (RelativeAverage.oneC (N := N)) 0) (ΩD := ΩD))))
    {μ : SequenceIndex.LBond S → Matrix (Fin N) (Fin N) ℂ} (hμ : ∀ c, μ c ∈ G.lie) :
    ∀ i z, WalkLocal.dirichletH1 hG ΩD (RelativeAverage.oneC (N := N)) 0 μ i z ∈ G.lie := by
  let d : PairConcrete.Data S N := ⟨fun _ => True, logM, RelativeAverage.oneC, 0, 1, S.ef ⁻¹' ΩD⟩
  set w := WalkLocal.retainedLayerInverseL hG ΩD RelativeAverage.oneC
    (WalkLocal.dirichletG1 hG ΩD (RelativeAverage.oneC (N := N)) 0) μ with hw
  have hP : WalkLocal.dirichletG1 hG ΩD (RelativeAverage.oneC (N := N)) 0
      (piF1 hG (S.ef ⁻¹' ΩD) (QseqStar S (fun _ => True) logM RelativeAverage.oneC w)) =
      WalkLocal.dirichletG1 hG ΩD (RelativeAverage.oneC (N := N)) 0
        (QseqStar S (fun _ => True) logM RelativeAverage.oneC w) := cinv_P (piF1_idem hG _) _
  change ∀ i z, WalkLocal.dirichletG1 hG ΩD (RelativeAverage.oneC (N := N)) 0
    (QseqStar S (fun _ => True) logM RelativeAverage.oneC w) i z ∈ G.lie
  rw [← hP]
  exact G1_oneC_mem_lie hG S ΩD hInv (BlockFormDirichlet.compressed_transpose_mem_lie S hG d
    (fun v _ hv c => Qseq_oneC_mem_lie hG S hv c) w (L_oneC_mem_lie hG S ΩD hInv hL hμ))

omit [NeZero N] in
lemma wpair_self_re_nonneg {ι : Type*} [Fintype ι] (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (u : ι → Matrix (Fin N) (Fin N) ℂ)
    (hu : ∀ i, (u i)ᴴ = u i) : 0 ≤ (ConcretePairing.wpair (fun i => (r i : ℂ)) u u).re := by
  simp only [ConcretePairing.wpair_apply, Complex.re_sum, Complex.re_ofReal_mul]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (hr i) ?_
  have : (ntr (u i * u i)).re = hs2 (u i) := by rw [hs2, hu i]
  rw [this]; exact hs2_nonneg _

/-- The three terms of `⟨u, Δ_𝖺v⟩` at the trivial pair: `⟨Du, Dv⟩ + ⟨RD^*v, D^*u⟩ + (𝖺a_c^{-2}Qv, Qu)`. -/
lemma DeltaAD_oneC_split (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) (u v : Form1 N (SequenceAverages.N0 S)) :
    ConcretePairing.pairForm1 (PairConcrete.aC S) u
      (SFBounds.DeltaAD S hG (fun _ => True) logM RelativeAverage.oneC 1 (S.ef ⁻¹' ΩD) (PairConcrete.aC_ne S) v) =
      pair2 (PairConcrete.aC S) (D1 (PairConcrete.aC S) RelativeAverage.oneC u)
          (D1 (PairConcrete.aC S) RelativeAverage.oneC v) +
        SequenceOperators.pairForm0 (PairConcrete.aC S)
          (SFBounds.RsD S hG (fun _ => True) logM RelativeAverage.oneC 1 (S.ef ⁻¹' ΩD)
            (SequenceOperators.Ds1L (PairConcrete.aC S) RelativeAverage.oneC v))
          (SequenceOperators.Ds1L (PairConcrete.aC S) RelativeAverage.oneC u) +
        SequenceIndex.pairLB S N (ConcretePairing.mulW
          (fun c : SequenceIndex.LBond S => (1 : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹)
          (Qseq S (fun _ => True) logM RelativeAverage.oneC v)) (Qseq S (fun _ => True) logM RelativeAverage.oneC u) := by
  simp only [SFBounds.DeltaAD, LinearMap.add_apply, map_add]
  have h1 := pair_hessLin_oneC hG (PairConcrete.aC_ne S) u v
  have h2 := SequenceOperators.D0L_transpose (PairConcrete.aC S) RelativeAverage.oneC
    (SFBounds.RsD S hG (fun _ => True) logM RelativeAverage.oneC 1 (S.ef ⁻¹' ΩD)
      (SequenceOperators.Ds1L (PairConcrete.aC S) RelativeAverage.oneC v)) u
  rw [ConcretePairing.pairForm1_symm] at h2
  have h3 := QseqStar_spec S (fun _ => True) logM RelativeAverage.oneC
    (ConcretePairing.mulW (fun c : SequenceIndex.LBond S => (1 : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹)
      (Qseq S (fun _ => True) logM RelativeAverage.oneC v)) u
  rw [ConcretePairing.pairForm1_symm] at h3
  simp only [LinearMap.comp_apply, SequenceAverages.constraintOp]
  rw [h1, h2]
  change _ + ConcretePairing.pairForm1 (PairConcrete.aC S) u (QseqStar S (fun _ => True) logM RelativeAverage.oneC
    (ConcretePairing.mulW (fun c : SequenceIndex.LBond S => (1 : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹)
      (Qseq S (fun _ => True) logM RelativeAverage.oneC v))) = _
  rw [h3]

omit [NeZero N] in
lemma pairLB_mulW_re (S : SeqDom) (f g : SequenceIndex.LBond S → Matrix (Fin N) (Fin N) ℂ)
    (hf : ∀ c, (f c)ᴴ = f c) (hg : f = g) :
    (SequenceIndex.pairLB S N (ConcretePairing.mulW
      (fun c : SequenceIndex.LBond S => (1 : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) f) g).re =
      ∑ c, c.ac ^ 2 * hs2 (f c) := by
  subst hg
  change (ConcretePairing.wpair (fun c : SequenceIndex.LBond S => ((c.ac ^ 4 : ℝ) : ℂ)) _ _).re = _
  simp only [ConcretePairing.wpair_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  change (((c.ac ^ 4 : ℝ) : ℂ) * ntr (((1 : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) • f c * f c)).re = _
  have hc : c.ac ≠ 0 := c.ac_pos.ne'
  rw [Matrix.smul_mul, ntr_smul, ← mul_assoc, one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul, show (ntr (f c * f c)).re = hs2 (f c) by rw [hs2, hf c]]
  congr 1
  field_simp

/-- **`lem:unit-form-trivial`(iii), the first term at the trivial pair**: for `μ` with values in `𝔤` on the bonds of
the layers in `Ω_D`, `⟨μ, ((QG₁Q^*)^{-1} - 𝖺)μ⟩ ≥ ⟨DA, DA⟩` with `A = H₁μ`, `Δ(id) = D^*D`, the term `⟨RD^*A, D^*A⟩`
being nonnegative and `QA = μ` on the bonds in `Ω_D`. -/
theorem trivial_first_bound (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT)))
    (hInv : WalkLocal.RetainedPropagatorInvertible hG ΩD (RelativeAverage.oneC (N := N)))
    (hK : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD))
      (WalkLocal.dirichletG1Operator hG ΩD (RelativeAverage.oneC (N := N)) 0)))
    (hL : IsUnit (kerLin (ι := BlockFormDirichlet.retainedLayerBonds S ΩD) (V := lieCE hG)
      (WalkLocal.retainedLayerGreenKernel hG RelativeAverage.oneC
        (WalkLocal.dirichletG1 hG ΩD (RelativeAverage.oneC (N := N)) 0) (ΩD := ΩD))))
    {μ : SequenceIndex.LBond S → Matrix (Fin N) (Fin N) ℂ} (hμ : ∀ c, μ c ∈ G.lie)
    (hsupp : ∀ c, c ∉ BlockFormDirichlet.retainedLayerBonds S ΩD → μ c = 0) :
    (pair2 (PairConcrete.aC S)
        (D1 (PairConcrete.aC S) RelativeAverage.oneC (WalkLocal.dirichletH1 hG ΩD RelativeAverage.oneC 0 μ))
        (D1 (PairConcrete.aC S) RelativeAverage.oneC (WalkLocal.dirichletH1 hG ΩD RelativeAverage.oneC 0 μ))).re ≤
      (SequenceIndex.pairLB S N μ (WalkLocal.retainedLayerInverseL hG ΩD RelativeAverage.oneC
          (WalkLocal.dirichletG1 hG ΩD (RelativeAverage.oneC (N := N)) 0) μ) -
        SequenceIndex.pairLB S N μ (ConcretePairing.mulW
          (fun c : SequenceIndex.LBond S => (1 : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) μ)).re := by
  classical
  let d : PairConcrete.Data S N := ⟨fun _ => True, logM, RelativeAverage.oneC, 0, 1, S.ef ⁻¹' ΩD⟩
  set F := WalkLocal.dirichletG1 hG ΩD (RelativeAverage.oneC (N := N)) 0 with hF
  set A := WalkLocal.dirichletH1 hG ΩD (RelativeAverage.oneC (N := N)) 0 μ with hA
  set Lμ := WalkLocal.retainedLayerInverseL hG ΩD RelativeAverage.oneC F μ with hLμ
  have hAR : ∀ i z, A i z ∈ G.lie := H1_oneC_mem_lie hG S ΩD hInv hL hμ
  have hAH : ∀ i z, (A i z)ᴴ = A i z := fun i z => (hAR i z).1
  have hLR : ∀ c, Lμ c ∈ G.lie := L_oneC_mem_lie hG S ΩD hInv hL hμ
  -- the first identity and `G₁ = (Δ_𝖺)^{-1}` at `𝐉 = 0`
  have h1 := unit_first_term hG S ΩD RelativeAverage.oneC 0 hK hL μ
  rw [dirichletG1Operator_zero, DeltaAD_oneC_split] at h1
  rw [h1]
  -- `QA = μ` on the bonds in `Ω_D`
  have hQA : ∀ c ∈ BlockFormDirichlet.retainedLayerBonds S ΩD,
      Qseq S (fun _ => True) logM RelativeAverage.oneC A c = μ c := fun c hc => by
    have h := WalkLocal.retainedLayerGreenSolve_projected hG RelativeAverage.oneC F (fun q => μ q.val) hL ⟨c, hc⟩
    have he : Lμ = BlockFormDirichlet.extendLayerData S (WalkLocal.retainedLayerGreenSolve hG RelativeAverage.oneC F
        (fun q => μ q.val)) := funext (WalkLocal.retainedLayerInverseL_apply hG ΩD RelativeAverage.oneC F μ)
    rw [← he] at h
    have hY : Qseq S (fun _ => True) logM RelativeAverage.oneC (F (QseqStar S (fun _ => True) logM
        RelativeAverage.oneC Lμ)) c ∈ G.lie := Y_oneC_mem_lie hG S ΩD hInv hLR c
    rw [RelativeAverage.piProj_self hG (GaugeGroup.lie_subset_lieC hY),
      RelativeAverage.piProj_self hG (GaugeGroup.lie_subset_lieC (hμ c))] at h
    exact h
  -- the term of `R` is nonnegative
  have hR : 0 ≤ (SequenceOperators.pairForm0 (PairConcrete.aC S)
      (SFBounds.RsD S hG (fun _ => True) logM RelativeAverage.oneC 1 (S.ef ⁻¹' ΩD)
        (SequenceOperators.Ds1L (PairConcrete.aC S) RelativeAverage.oneC A))
      (SequenceOperators.Ds1L (PairConcrete.aC S) RelativeAverage.oneC A)).re := by
    set g := SequenceOperators.Ds1L (PairConcrete.aC S) RelativeAverage.oneC A with hg
    set Rg := SFBounds.RsD S hG (fun _ => True) logM RelativeAverage.oneC 1 (S.ef ⁻¹' ΩD) g with hRg
    have hidem : SFBounds.RsD S hG (fun _ => True) logM RelativeAverage.oneC 1 (S.ef ⁻¹' ΩD) Rg = Rg :=
      Rop_idem (piF0_idem hG _) (P_cinv (piF0_idem hG _)) (cinv_P (piF0_idem hG _)) (SFBounds.piB_idem S hG _)
        hInv.2.1 g
    have hsym := SFBounds.RsD_symm S hG d hInv.1 hInv.2.1 Rg g
    have e : SequenceOperators.pairForm0 (PairConcrete.aC S) Rg g =
        SequenceOperators.pairForm0 (PairConcrete.aC S) Rg Rg :=
      (congrArg (fun x => SequenceOperators.pairForm0 (PairConcrete.aC S) x g) hidem.symm).trans hsym
    rw [e]
    have e2 : SequenceOperators.pairForm0 (N := N) (n := SequenceAverages.N0 S) (PairConcrete.aC S) =
        ConcretePairing.wpair (fun _ => (((SequenceAverages.a0 S) ^ 4 : ℝ) : ℂ)) := by
      rw [SequenceOperators.pairForm0]; congr 1; funext; push_cast; rfl
    rw [e2]
    exact wpair_self_re_nonneg _ (fun _ => by have := SequenceAverages.a0_pos S; positivity) _
      (RsD_oneC_herm hG S ΩD hInv _ (Ds1_oneC_herm _ hAH))
  -- the constraint terms
  have hQAH : ∀ c, (Qseq S (fun _ => True) logM RelativeAverage.oneC A c)ᴴ =
      Qseq S (fun _ => True) logM RelativeAverage.oneC A c := fun c => (Qseq_oneC_mem_lie hG S hAR c).1
  have hc1 := pairLB_mulW_re S _ _ hQAH rfl
  have hc2 : (SequenceIndex.pairLB S N μ (ConcretePairing.mulW
      (fun c : SequenceIndex.LBond S => (1 : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) μ)).re = ∑ c, c.ac ^ 2 * hs2 (μ c) := by
    rw [SequenceIndex.pairLB_symm]; exact pairLB_mulW_re S _ _ (fun c => (hμ c).1) rfl
  have hc : ∑ c, c.ac ^ 2 * hs2 (μ c) ≤
      ∑ c, c.ac ^ 2 * hs2 (Qseq S (fun _ => True) logM RelativeAverage.oneC A c) := by
    refine Finset.sum_le_sum fun c _ => ?_
    by_cases hc : c ∈ BlockFormDirichlet.retainedLayerBonds S ΩD
    · rw [hQA c hc]
    · rw [hsupp c hc]
      simp only [hs2, Matrix.conjTranspose_zero, Matrix.zero_mul, ntr, Matrix.trace_zero, mul_zero,
        Complex.zero_re]
      exact mul_nonneg (sq_nonneg _) (hs2_nonneg _)
  simp only [Complex.sub_re, Complex.add_re]
  rw [hc1, hc2]
  linarith

omit [NeZero N] in
/-- **`B̃ = B̄` at `V^{(n)} = id`**: the part of the first order of `(1/i)log((e^{iB})(y, x))` is the mean
`B̄(y, x) = |𝐆(y, x)|⁻¹Σ_Γ B(Γ)` of the sums along the paths of `𝐆(y, x)`. -/
theorem Btil_oneC {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (x : Pts h) :
    Btil (RelativeAverage.oneC (N := N)) y h x =
      ((RelativeAverage.nG h x : ℂ))⁻¹ • ∑ i, RelativeAverage.bsG (N := N) y h x i := by
  have hd := (RelativeAverage.hasFDerivAt_logTrans_one (N := N) y h x).fun_const_smul (1 / Complex.I : ℂ)
  rw [Btil, hd.fderiv, smul_smul, show (1 / Complex.I * Complex.I : ℂ) = 1 by field_simp, one_smul]

omit [NeZero N] in
open Classical in
/-- **`eq:unit-gauge-fixing` at `V^{(n)} = id`**: `𝐆^{(2)}(B) = Σ_{y ∈ Γ_{n+1}} Σ_{x ∈ B¹(y) \ {y}} tr B̄(y, x)²`. -/
theorem G2_oneC (S : SeqDom) (n : ℕ) (B : Form1 N (nn (hS S) S.mT S.k n)) :
    G2 S n (RelativeAverage.oneC (N := N)) B =
      ∑ y ∈ Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) => levelPoint S (n + 1) y ∈ S.Γ (n + 1)),
        ∑ x ∈ Finset.univ.filter (fun x : Pts (hS S) => offP (hS S) x ≠ 0),
          ntr ((((RelativeAverage.nG (hS S) x : ℂ))⁻¹ •
              ∑ i, RelativeAverage.bsG (N := N) (up (hS S) S.mT S.k n y) (hS S) x i) B *
            (((RelativeAverage.nG (hS S) x : ℂ))⁻¹ •
              ∑ i, RelativeAverage.bsG (N := N) (up (hS S) S.mT S.k n y) (hS S) x i) B) := by
  simp only [G2, Btil_oneC]

omit [NeZero N] in
lemma embB_mem_lie (S : SeqDom) (n : ℕ) {B : Form1 N (nn (hS S) S.mT S.k n)} (hB : ∀ μ x, B μ x ∈ G.lie)
    (c : LBond (oldSeq S n)) : embB S n B c ∈ G.lie := by
  classical
  unfold embB
  split_ifs
  · rw [← Complex.ofReal_inv]; exact G.smul_mem_lie (hB _ _) _
  · exact G.zero_mem_lie

/-- **`lem:unit-form-trivial`(iii), the first inequality before the circulations**: at the trivial pair `(id, 0)`
of the old sequence, with `V^{(n)} = id`, for `B` with values in `𝔤` regarded as a function on the bonds of the
layers in `Ω_D`, `re⟨B, Δ^{(n)}B⟩ ≥ re⟨DA, DA⟩ + re𝐆^{(2)}(B)` with `A = H₁B`, under the conditions of
`thm:landau-operators` on the old sequence. -/
theorem unitForm_trivial {L M₁ R₁ : ℕ} {ϱb ā₀ cPair c₄ cRS cDiv : ℝ}
    (hT : WalkLocal.RetainedLandauOperatorsLargeTorusTheorem hG L M₁ R₁ ϱb ā₀ cPair c₄ cRS cDiv)
    (S : SeqDom) (n : ℕ) (hL : S.L = L) (hM : M₁ ≤ S.L ^ S.mM) (hR : R₁ ≤ S.R)
    (hϱ : ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (ΩD : Set (Tor (ellT S.L S.mT))) (hW : (oldSeq S n).IsWide ΩD)
    (hD : ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), WalkBridge.GridDirichlet (oldSeq S n) hM hR ΩD)
    {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hσ : σ.Vref = RelativeAverage.oneC)
    (B : Form1 N (nn (hS S) S.mT S.k n)) (hB : ∀ μ x, B μ x ∈ G.lie)
    (hsupp : ∀ c, c ∉ BlockFormDirichlet.retainedLayerBonds (oldSeq S n) ΩD → embB S n B c = 0) :
    (pair2 (PairConcrete.aC (oldSeq S n))
        (D1 (PairConcrete.aC (oldSeq S n)) RelativeAverage.oneC
          (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD RelativeAverage.oneC 0 (embB S n B)))
        (D1 (PairConcrete.aC (oldSeq S n)) RelativeAverage.oneC
          (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD RelativeAverage.oneC 0 (embB S n B)))).re +
        (G2 S n RelativeAverage.oneC B).re ≤
      (unitForm hG S n ΩD RelativeAverage.oneC 0 σ B).re := by
  obtain ⟨hInv, hK, hLay⟩ := trivial_landau hG hT (oldSeq S n) hL hM hR hϱ h10 ΩD hW hD
  have h1 := trivial_first_bound hG (oldSeq S n) ΩD hInv hK hLay (embB_mem_lie S n hB) hsupp
  have hw : (fun c : LBond (oldSeq S n) => (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) =
      fun c : LBond (oldSeq S n) => (1 : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹ := funext fun c => (one_mul _).symm
  simp only [unitForm, firstOp, hσ, map_zero, mul_zero, sub_zero, LinearMap.sub_apply, map_sub, Complex.add_re, hw]
  linarith

end Trivial

/-! ### (U3) The circulations at the trivial configuration -/

section Circulations

open Lattices LatticePaths
open scoped Matrix.Norms.L2Operator Matrix


/-- **The circulation** `(∂W)(p_{μν}(y))`, the sum of the values of `W` around the plaquette. -/
def circ {n : ℕ} [NeZero n] (W : Form1 N n) (μ ν : Fin 4) (y : Site n) : Matrix (Fin N) (Fin N) ℂ :=
  W μ y + W ν (y + unit n μ) - W μ (y + unit n ν) - W ν y

/-- The sum `W([z, z + Le_κ])` along the straight path of `L` bonds. -/
def segS {n : ℕ} [NeZero n] (L : ℕ) (W : Form1 N n) (κ : Fin 4) (z : Site n) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ j ∈ Finset.range L, W κ (z + j • unit n κ)

/-- **The discrete theorem of Stokes on an `L × L` square**: `W(∂□) = Σ_{p ⊂ □}(∂W)(p)`. -/
theorem stokes {n : ℕ} [NeZero n] (L : ℕ) (W : Form1 N n) (μ ν : Fin 4) (z : Site n) :
    segS L W μ z + segS L W ν (z + L • unit n μ) - segS L W μ (z + L • unit n ν) - segS L W ν z =
      ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L, circ W μ ν (z + a • unit n μ + b • unit n ν) := by
  have hsplit : ∀ a b : ℕ, circ W μ ν (z + a • unit n μ + b • unit n ν) =
      (W μ (z + a • unit n μ + b • unit n ν) - W μ (z + a • unit n μ + (b + 1) • unit n ν)) +
        (W ν (z + (a + 1) • unit n μ + b • unit n ν) - W ν (z + a • unit n μ + b • unit n ν)) := by
    intro a b
    have e1 : z + a • unit n μ + b • unit n ν + unit n μ = z + (a + 1) • unit n μ + b • unit n ν := by
      rw [succ_nsmul]; abel
    have e2 : z + a • unit n μ + b • unit n ν + unit n ν = z + a • unit n μ + (b + 1) • unit n ν := by
      rw [succ_nsmul]; abel
    simp only [circ, e1, e2]; abel
  have hA : ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L,
      (W μ (z + a • unit n μ + b • unit n ν) - W μ (z + a • unit n μ + (b + 1) • unit n ν)) =
      segS L W μ z - segS L W μ (z + L • unit n ν) := by
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_range_sub' (fun b => W μ (z + a • unit n μ + b • unit n ν)) L]
    simp only [segS, zero_smul, add_zero, Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1; abel
  have hB : ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L,
      (W ν (z + (a + 1) • unit n μ + b • unit n ν) - W ν (z + a • unit n μ + b • unit n ν)) =
      segS L W ν (z + L • unit n μ) - segS L W ν z := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun b _ => Finset.sum_range_sub (fun a => W ν (z + a • unit n μ + b • unit n ν)) L]
    simp only [segS, zero_smul, add_zero, Finset.sum_sub_distrib]
  simp only [hsplit, Finset.sum_add_distrib, hA, hB]
  abel

open MultiscaleAverages BlockPaths RelativeAverage SequenceAverages

/-- `up(e_μ) = Le_μ`. -/
lemma up_unit (h m k j : ℕ) (μ : Fin 4) :
    up h m k j (unit (nn h m k (j + 1)) μ) = (2 * h + 1) • unit (nn h m k j) μ := by
  funext ν
  have h2 : 1 < nn h m k (j + 1) := by unfold nn; have := Nat.one_le_pow (m + (k - (j + 1))) (2 * h + 1) (by omega); omega
  haveI : Fact (1 < nn h m k (j + 1)) := ⟨h2⟩
  simp only [LevelsBridge.up_apply, unit, Pi.smul_apply]
  by_cases hν : ν = μ
  · subst hν; simp [ZMod.val_one]
  · simp [Pi.single_apply, hν]

/-- `L·Q(id)B` as the average over the block of the sums along the straight paths: `L⁻⁴Σ_x W([x, x + Le_κ])`. -/
lemma TsumL_eq_segS {n : ℕ} [NeZero n] (y : Site n) (κ : Fin 4) (h : ℕ) (W : Form1 N n) :
    TsumL y κ h W = (((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹ • ∑ x : Pts h, segS (2 * h + 1) W κ (ofs y (offP h x)) := by
  simp only [TsumL, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have hz : segZ κ (ofs y (offP h x)) ((2 * h + 1 : ℕ) : ℤ) = seg κ true (ofs y (offP h x)) (2 * h + 1) := by
    simp only [segZ]; rw [if_pos (by positivity)]; congr 1
  rw [hz, BsumL_seg_true]
  simp [segS, ContinuousLinearMap.coe_sum', Finset.sum_apply]

/-- **One step of the line averages**: `(TW)_κ(y) = L⁻⁴Σ_{x ∈ B¹(y)}W([x, x + Le_κ])` on the coarse lattice. -/
def tstep (h m k j : ℕ) (W : Form1 N (nn h m k j)) : Form1 N (nn h m k (j + 1)) :=
  fun κ y => TsumL (up h m k j y) κ h W

/-- **The circulation of the line averages**: `(∂TW)(p') = L⁻⁴Σ_{x ∈ B¹(y)}Σ_{p ⊂ □_x}(∂W)(p)`. -/
theorem circ_tstep (h m k j : ℕ) (hj : j < k) (W : Form1 N (nn h m k j)) (μ ν : Fin 4)
    (y : Site (nn h m k (j + 1))) :
    circ (tstep h m k j W) μ ν y = (((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹ • ∑ x : Pts h,
      ∑ a ∈ Finset.range (2 * h + 1), ∑ b ∈ Finset.range (2 * h + 1),
        circ W μ ν (ofs (up h m k j y) (offP h x) + a • unit _ μ + b • unit _ ν) := by
  have hsh : ∀ (κ : Fin 4) (d : Fin 4 → ℤ), ofs (up h m k j (y + unit _ κ)) d =
      ofs (up h m k j y) d + (2 * h + 1) • unit _ κ := fun κ d => by
    rw [LevelsBridge.up_add h m k j hj, up_unit]; unfold ofs; abel
  simp only [circ, tstep, TsumL_eq_segS, hsh, ← smul_add, ← smul_sub, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  exact stokes (2 * h + 1) W μ ν _

/-- **The blocks `B¹(y)`, `y ∈ T^{(j+1)}`, partition `T^{(j)}`**: `(y, x) ↦ Ly + x` is a bijection. -/
theorem blockDec_bijective (h m k j : ℕ) (hj : j < k) :
    Function.Bijective (fun p : Site (nn h m k (j + 1)) × Pts h => ofs (up h m k j p.1) (offP h p.2)) := by
  have hinj : Function.Injective (fun p : Site (nn h m k (j + 1)) × Pts h => ofs (up h m k j p.1) (offP h p.2)) := by
    rintro ⟨y, x⟩ ⟨y', x'⟩ e
    obtain ⟨hy, hx⟩ := ofs_up_inj hj (offP_inM h x) (offP_inM h x') e
    refine Prod.ext hy (funext fun σ => Fin.ext ?_)
    have := congrFun hx σ
    simp only [offP] at this
    change ((x σ : ℕ) : ℤ) - h = ((x' σ : ℕ) : ℤ) - h at this
    show (x σ : ℕ) = (x' σ : ℕ)
    omega
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩
  simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  rw [nn_succ h m k j hj, mul_pow, mul_comm]

/-- **Cauchy–Schwarz for one step**: `|(∂TW)(p')|² ≤ L⁻²Σ_{x}Σ_{p ⊂ □_x}|(∂W)(p)|²`. -/
theorem hs2_circ_tstep_le (h m k j : ℕ) (hj : j < k) (W : Form1 N (nn h m k j)) (μ ν : Fin 4)
    (y : Site (nn h m k (j + 1))) :
    hs2 (circ (tstep h m k j W) μ ν y) ≤ (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ∑ x : Pts h,
      ∑ a ∈ Finset.range (2 * h + 1), ∑ b ∈ Finset.range (2 * h + 1),
        hs2 (circ W μ ν (ofs (up h m k j y) (offP h x) + a • unit _ μ + b • unit _ ν)) := by
  set L := 2 * h + 1 with hL
  have hL0 : (0 : ℝ) < L := by positivity
  set f : Pts h × ℕ × ℕ → Matrix (Fin N) (Fin N) ℂ := fun t =>
    circ W μ ν (ofs (up h m k j y) (offP h t.1) + t.2.1 • unit _ μ + t.2.2 • unit _ ν) with hf
  have hsum : ∀ g : Pts h × ℕ × ℕ → Matrix (Fin N) (Fin N) ℂ, ∑ x : Pts h, ∑ a ∈ Finset.range L,
      ∑ b ∈ Finset.range L, g (x, a, b) = ∑ t ∈ Finset.univ ×ˢ (Finset.range L ×ˢ Finset.range L), g t := by
    intro g; rw [Finset.sum_product]; refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.sum_product]
  have hsumR : ∀ g : Pts h × ℕ × ℕ → ℝ, ∑ x : Pts h, ∑ a ∈ Finset.range L,
      ∑ b ∈ Finset.range L, g (x, a, b) = ∑ t ∈ Finset.univ ×ˢ (Finset.range L ×ˢ Finset.range L), g t := by
    intro g; rw [Finset.sum_product]; refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.sum_product]
  have hcard : (Finset.univ ×ˢ (Finset.range L ×ˢ Finset.range L) : Finset (Pts h × ℕ × ℕ)).card = L ^ 6 := by
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      Finset.card_range]; ring
  rw [circ_tstep h m k j hj, hsum f, hsumR (fun t => hs2 (f t)), RegularAverages.hs2_smul]
  have hcs := SFBounds.hs2_sum_le_card (Finset.univ ×ˢ (Finset.range L ×ˢ Finset.range L)) f
  rw [hcard] at hcs
  have hn : ‖((((L : ℕ) : ℂ) ^ 4)⁻¹ : ℂ)‖ ^ 2 = (((L : ℝ) ^ 4) ^ 2)⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_natCast, inv_pow]
  rw [hn]
  calc (((L : ℝ) ^ 4) ^ 2)⁻¹ * hs2 (∑ t ∈ Finset.univ ×ˢ (Finset.range L ×ˢ Finset.range L), f t)
      ≤ (((L : ℝ) ^ 4) ^ 2)⁻¹ * (((L ^ 6 : ℕ) : ℝ) * ∑ t ∈ Finset.univ ×ˢ (Finset.range L ×ˢ Finset.range L),
        hs2 (f t)) := mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = ((L : ℝ) ^ 2)⁻¹ * ∑ t ∈ Finset.univ ×ˢ (Finset.range L ×ˢ Finset.range L), hs2 (f t) := by
      push_cast; field_simp

/-- **The energy does not increase**: `Σ_{p'}|(∂TW)(p')|² ≤ Σ_p|(∂W)(p)|²`, the sums over all the plaquettes of
the plane `(μ, ν)` of `T^{(j+1)}` and of `T^{(j)}`. -/
theorem energy_tstep (h m k j : ℕ) (hj : j < k) (W : Form1 N (nn h m k j)) (μ ν : Fin 4) :
    ∑ y : Site (nn h m k (j + 1)), hs2 (circ (tstep h m k j W) μ ν y) ≤
      ∑ z : Site (nn h m k j), hs2 (circ W μ ν z) := by
  set L := 2 * h + 1 with hL
  have hL0 : (0 : ℝ) < L := by positivity
  have hbij := blockDec_bijective h m k j hj
  calc ∑ y : Site (nn h m k (j + 1)), hs2 (circ (tstep h m k j W) μ ν y)
      ≤ ∑ y : Site (nn h m k (j + 1)), ((L : ℝ) ^ 2)⁻¹ * ∑ x : Pts h, ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L,
          hs2 (circ W μ ν (ofs (up h m k j y) (offP h x) + a • unit _ μ + b • unit _ ν)) :=
        Finset.sum_le_sum fun y _ => hs2_circ_tstep_le h m k j hj W μ ν y
    _ = ((L : ℝ) ^ 2)⁻¹ * ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L,
          ∑ p : Site (nn h m k (j + 1)) × Pts h,
            hs2 (circ W μ ν (ofs (up h m k j p.1) (offP h p.2) + a • unit _ μ + b • unit _ ν)) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [← Fintype.sum_prod_type' (f := fun (i : Site (nn h m k (j + 1))) (x : Pts h) =>
          ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L,
            hs2 (circ W μ ν (ofs (up h m k j i) (offP h x) + a • unit _ μ + b • unit _ ν)))]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
    _ = ((L : ℝ) ^ 2)⁻¹ * ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L,
          ∑ z : Site (nn h m k j), hs2 (circ W μ ν z) := by
        congr 1
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Function.Bijective.sum_comp hbij (fun z => hs2 (circ W μ ν (z + a • unit _ μ + b • unit _ ν)))]
        exact Fintype.sum_equiv (Equiv.addRight (a • unit _ μ + b • unit _ ν)) _ _ fun z => by
          simp [add_assoc]
    _ = ∑ z : Site (nn h m k j), hs2 (circ W μ ν z) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- **`W_j = a_jQ_j(id)A`**, the dimensionless averages of `A` at the trivial configuration. -/
def Wq (S : SeqDom) (A : Form1 N (SequenceAverages.N0 S)) (j : ℕ) : Form1 N (nn (SequenceAverages.hS S) S.mT S.k j) :=
  ((Lattices.sp S.L S.k j : ℝ) : ℂ) • Qcomp (SequenceAverages.hS S) S.mT S.k (fun _ => True) logM oneC j A

/-- `W_{j+1} = TW_j`: one step of `Q(id)` is the line average, with `a_{j+1} = La_j`. -/
theorem Wq_succ (S : SeqDom) (A : Form1 N (SequenceAverages.N0 S)) (j : ℕ) :
    Wq S A (j + 1) = tstep (SequenceAverages.hS S) S.mT S.k j (Wq S A j) := by
  funext κ y
  have hL : (S.L : ℂ) = ((2 * SequenceAverages.hS S + 1 : ℕ) : ℂ) := by rw [SequenceAverages.L_eq S]
  have hL0 : ((2 * SequenceAverages.hS S + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hQ := Qlin_oneC (N := N) (up (SequenceAverages.hS S) S.mT S.k j y) κ (SequenceAverages.hS S)
  simp only [Wq, tstep, Pi.smul_apply, Qcomp_succ, LinearMap.comp_apply, Qstep_apply, LevelsBridge.mpow_oneC,
    map_smul]
  rw [← hQ, ContinuousLinearMap.smul_apply, smul_smul, Lattices.SeqDom.sp_succ]
  congr 1
  push_cast
  rw [hL]; push_cast; ring

/-- **The energy of the averages does not increase**: `Σ_{p'}|(∂W_j)(p')|² ≤ Σ_p|(∂W_0)(p)|²` in each plane. -/
theorem energy_Wq (S : SeqDom) (A : Form1 N (SequenceAverages.N0 S)) (μ ν : Fin 4) :
    ∀ j ≤ S.k, ∑ y, hs2 (circ (Wq S A j) μ ν y) ≤ ∑ z, hs2 (circ (Wq S A 0) μ ν z)
  | 0, _ => le_rfl
  | j + 1, hj => by
    rw [Wq_succ]
    exact (energy_tstep _ _ _ j (by omega) _ μ ν).trans (energy_Wq S A μ ν j (by omega))

/-- At `id`, `(DA)_{μν}(x) = a⁻²(∂aA)(p_{μν}(x))`, so `⟨DA, DA⟩ = Σ_{μ<ν}Σ_x |(∂aA)(p_{μν}(x))|²` for `A` hermitian. -/
theorem pair2_D1_oneC (S : SeqDom) {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ μ x, (A μ x)ᴴ = A μ x) :
    (pair2 (PairConcrete.aC S) (D1 (PairConcrete.aC S) oneC A) (D1 (PairConcrete.aC S) oneC A)).re =
      ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then ∑ x, hs2 (circ (Wq S A 0) μ ν x) else 0 := by
  have ha : (SequenceAverages.a0 S) ≠ 0 := (SequenceAverages.a0_pos S).ne'
  have hD : ∀ μ ν x, D1 (PairConcrete.aC S) oneC A μ ν x = (PairConcrete.aC S)⁻¹ • circ A μ ν x := by
    intro μ ν x
    simp only [D1, Dfw, oneC, Ad, circ, _root_.inv_one, Units.val_one, one_mul, mul_one]
    rw [← smul_sub]; congr 1; abel
  have hW0 : Wq S A 0 = (PairConcrete.aC S) • A := by
    simp only [Wq, Qcomp_zero, LinearMap.id_apply, PairConcrete.aC, Lattices.sp, pow_zero, one_mul]
  simp only [pair2, pair0, Complex.re_sum]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  split_ifs
  · simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hc : (circ A μ ν x)ᴴ = circ A μ ν x := by
      simp only [circ, Matrix.conjTranspose_sub, Matrix.conjTranspose_add, hA]
    rw [hD, hW0]
    have hcirc : circ ((PairConcrete.aC S) • A) μ ν x = (PairConcrete.aC S) • circ A μ ν x := by
      simp only [circ, Pi.smul_apply, smul_add, smul_sub]
    rw [hcirc, RegularAverages.hs2_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ntr_smul, ← mul_assoc]
    have h1 : (ntr (circ A μ ν x * circ A μ ν x)).re = hs2 (circ A μ ν x) := by rw [hs2, hc]
    simp only [PairConcrete.aC, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
      Complex.re_ofReal_mul, h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    field_simp
  · rfl

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- **`QH₁μ = μ` on the bonds of the layers in `Ω_D`** at the trivial pair, for `μ` with values in `𝔤`. -/
theorem QH1_oneC (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT)))
    (hInv : WalkLocal.RetainedPropagatorInvertible hG ΩD (oneC (N := N)))
    (hL : IsUnit (kerLin (ι := BlockFormDirichlet.retainedLayerBonds S ΩD) (V := lieCE hG)
      (WalkLocal.retainedLayerGreenKernel hG oneC (WalkLocal.dirichletG1 hG ΩD (oneC (N := N)) 0) (ΩD := ΩD))))
    {μ : SequenceIndex.LBond S → Matrix (Fin N) (Fin N) ℂ} (hμ : ∀ c, μ c ∈ G.lie)
    {c : SequenceIndex.LBond S} (hc : c ∈ BlockFormDirichlet.retainedLayerBonds S ΩD) :
    Qseq S (fun _ => True) logM oneC (WalkLocal.dirichletH1 hG ΩD oneC 0 μ) c = μ c := by
  set F := WalkLocal.dirichletG1 hG ΩD (oneC (N := N)) 0 with hF
  set Lμ := WalkLocal.retainedLayerInverseL hG ΩD oneC F μ with hLμ
  have hLR : ∀ c, Lμ c ∈ G.lie := L_oneC_mem_lie hG S ΩD hInv hL hμ
  have h := WalkLocal.retainedLayerGreenSolve_projected hG oneC F (fun q => μ q.val) hL ⟨c, hc⟩
  have he : Lμ = BlockFormDirichlet.extendLayerData S (WalkLocal.retainedLayerGreenSolve hG oneC F
      (fun q => μ q.val)) := funext (WalkLocal.retainedLayerInverseL_apply hG ΩD oneC F μ)
  rw [← he] at h
  have hY : Qseq S (fun _ => True) logM oneC (F (QseqStar S (fun _ => True) logM oneC Lμ)) c ∈ G.lie :=
    Y_oneC_mem_lie hG S ΩD hInv hLR c
  rw [RelativeAverage.piProj_self hG (GaugeGroup.lie_subset_lieC hY),
    RelativeAverage.piProj_self hG (GaugeGroup.lie_subset_lieC (hμ c))] at h
  exact h

omit [NeZero N] in
lemma levelPoint_injective (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) : Function.Injective (RetainedGauge.levelPoint S n) :=
  fun x x' e => by rw [← RetainedInteriorStraddling.levelCoordinates S hn x, e,
    RetainedInteriorStraddling.levelCoordinates S hn x']

/-- **On a bond of the layer `n` in `Ω_D`, `a_n(Q_nH₁B)(b) = B(b)`** at the trivial pair, for `B` with values in `𝔤`
which vanishes off `𝖻(𝒪)`. -/
theorem Wq_eq_B (S : SeqDom) (n : ℕ) (hn : n < S.k) (ΩD : Set (Tor (ellT S.L S.mT)))
    {B : Form1 N (nn (SequenceAverages.hS S) S.mT S.k n)}
    (hB0 : ∀ b : Fin 4 × Site (nn (SequenceAverages.hS S) S.mT S.k n), b ∉ RetainedUnit.bO S n → B b.1 b.2 = 0)
    {κ : Fin 4} {z : Site (nn (SequenceAverages.hS S) S.mT S.k n)}
    (hlay : SequenceIndex.IsLayerBond (oldSeq S n) (n, RetainedGauge.levelPoint S n z, κ))
    (hQ : Qseq (oldSeq S n) (fun _ => True) logM oneC
      (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD oneC 0 (embB S n B)) ⟨_, hlay⟩ = embB S n B ⟨_, hlay⟩) :
    Wq S (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD oneC 0 (embB S n B)) n κ z = B κ z := by
  classical
  set c : SequenceIndex.LBond (oldSeq S n) := ⟨_, hlay⟩ with hcdef
  have hQc : Qseq (oldSeq S n) (fun _ => True) logM oneC
      (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD oneC 0 (embB S n B)) c =
      Qcomp (SequenceAverages.hS S) S.mT S.k (fun _ => True) logM oneC n
        (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD oneC 0 (embB S n B)) κ z := by
    change Qcomp (SequenceAverages.hS S) S.mT S.k (fun _ => True) logM oneC n _ κ
      (SequenceAverages.crd (oldSeq S n) n (RetainedGauge.levelPoint S n z)) = _
    rw [show SequenceAverages.crd (oldSeq S n) n (RetainedGauge.levelPoint S n z) = z from
      RetainedInteriorStraddling.levelCoordinates (oldSeq S n) (j := n) hn.le z]
  have hac : c.ac = Lattices.sp S.L S.k n := rfl
  simp only [Wq, Pi.smul_apply]
  rw [← hQc, hQ]
  unfold embB
  by_cases hb : ((κ, z) : Fin 4 × Site _) ∈ RetainedUnit.bO S n
  · have hex : ∃ b ∈ RetainedUnit.bO S n, ((n, RetainedGauge.levelPoint S n b.2, b.1) :
        ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1 := ⟨(κ, z), hb, rfl⟩
    rw [dif_pos hex]
    obtain ⟨_, he⟩ := hex.choose_spec
    have he1 : hex.choose.1 = κ := congrArg (fun q => q.2.2) he
    have he2 : hex.choose.2 = z := levelPoint_injective S hn.le (congrArg (fun q => q.2.1) he)
    rw [he1, he2, hac, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Lattices.sp_pos S.Lpos n).ne', Complex.ofReal_one, one_smul]
  · have hex : ¬ ∃ b ∈ RetainedUnit.bO S n, ((n, RetainedGauge.levelPoint S n b.2, b.1) :
        ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1 := by
      rintro ⟨b, hbO, he⟩
      have he1 : b.1 = κ := congrArg (fun q => q.2.2) he
      have he2 : b.2 = z := levelPoint_injective S hn.le (congrArg (fun q => q.2.1) he)
      exact hb (by rw [← he1, ← he2]; exact hbO)
    rw [dif_neg hex, smul_zero, hB0 _ hb]

/-- A bond `(κ, z)` of `T^{(n)}` is a bond of the layer `n` of the old sequence in `Ω_D`. -/
def RetBond (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT))) (κ : Fin 4)
    (z : Site (nn (SequenceAverages.hS S) S.mT S.k n)) : Prop :=
  ∃ hlay : SequenceIndex.IsLayerBond (oldSeq S n) (n, RetainedGauge.levelPoint S n z, κ),
    (⟨_, hlay⟩ : SequenceIndex.LBond (oldSeq S n)) ∈ BlockFormDirichlet.retainedLayerBonds (oldSeq S n) ΩD

/-- The four bonds of the plaquette `p_{μν}(y)` are bonds of the layer `n` of the old sequence in `Ω_D`. -/
def RetPlaq (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT))) (μ ν : Fin 4)
    (y : Site (nn (SequenceAverages.hS S) S.mT S.k n)) : Prop :=
  RetBond S n ΩD μ y ∧ RetBond S n ΩD ν (y + unit _ μ) ∧ RetBond S n ΩD μ (y + unit _ ν) ∧ RetBond S n ΩD ν y

omit [NeZero N] in
lemma sum_planes {n : ℕ} [NeZero n] (f : Fin 4 × Fin 4 × Site n → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 × Site n => p.1 < p.2.1), f p =
      ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then ∑ y, f (μ, ν, y) else 0 := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ν _ => ?_
  split_ifs with h <;> simp [h]

/-- **`lem:unit-form-trivial`(iii), the circulations**: at the trivial pair, for `B` with values in `𝔤` vanishing
off `𝖻(𝒪)` and a set `P` of plaquettes of `T^{(n)}` whose bonds are bonds of the layer `n` in `Ω_D`,
`Σ_{p ∈ P}|(∂B)(p)|² ≤ ⟨DA, DA⟩` with `A = H₁B`. -/
theorem circ_B_le (S : SeqDom) (n : ℕ) (hn : n < S.k) (ΩD : Set (Tor (ellT S.L S.mT)))
    {B : Form1 N (nn (SequenceAverages.hS S) S.mT S.k n)}
    (hB0 : ∀ b : Fin 4 × Site (nn (SequenceAverages.hS S) S.mT S.k n), b ∉ RetainedUnit.bO S n → B b.1 b.2 = 0)
    (hQ : ∀ c ∈ BlockFormDirichlet.retainedLayerBonds (oldSeq S n) ΩD, Qseq (oldSeq S n) (fun _ => True) logM oneC
      (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD oneC 0 (embB S n B)) c = embB S n B c)
    (hAH : ∀ μ x, (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD oneC 0 (embB S n B) μ x)ᴴ =
      WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD oneC 0 (embB S n B) μ x)
    (P : Finset (Fin 4 × Fin 4 × Site (nn (SequenceAverages.hS S) S.mT S.k n)))
    (hP : ∀ p ∈ P, p.1 < p.2.1 ∧ RetPlaq S n ΩD p.1 p.2.1 p.2.2) :
    ∑ p ∈ P, hs2 (circ B p.1 p.2.1 p.2.2) ≤
      (pair2 (PairConcrete.aC S) (D1 (PairConcrete.aC S) oneC
          (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD oneC 0 (embB S n B)))
        (D1 (PairConcrete.aC S) oneC (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD oneC 0 (embB S n B)))).re := by
  set A := WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD oneC 0 (embB S n B) with hA
  have hbond : ∀ κ z, RetBond S n ΩD κ z → Wq S A n κ z = B κ z := fun κ z ⟨hlay, hret⟩ =>
    Wq_eq_B hG S n hn ΩD hB0 hlay (hQ _ hret)
  have hcirc : ∀ p ∈ P, circ B p.1 p.2.1 p.2.2 = circ (Wq S A n) p.1 p.2.1 p.2.2 := fun p hp => by
    obtain ⟨-, h1, h2, h3, h4⟩ := hP p hp
    simp only [circ, hbond _ _ h1, hbond _ _ h2, hbond _ _ h3, hbond _ _ h4]
  rw [Finset.sum_congr rfl fun p hp => by rw [hcirc p hp]]
  refine le_of_le_of_eq ?_ (pair2_D1_oneC S (A := A) hAH).symm
  calc ∑ p ∈ P, hs2 (circ (Wq S A n) p.1 p.2.1 p.2.2)
      ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 × Site (nn (SequenceAverages.hS S) S.mT S.k n) =>
          p.1 < p.2.1), hs2 (circ (Wq S A n) p.1 p.2.1 p.2.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ _, (hP p hp).1⟩)
          fun _ _ _ => hs2_nonneg _
    _ = ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then ∑ y, hs2 (circ (Wq S A n) μ ν y) else 0 :=
        sum_planes (fun p => hs2 (circ (Wq S A n) p.1 p.2.1 p.2.2))
    _ ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then ∑ x, hs2 (circ (Wq S A 0) μ ν x) else 0 := by
        refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
        split_ifs
        · exact energy_Wq S A μ ν n hn.le
        · exact le_rfl

/-- **`lem:unit-form-trivial`(iii), the first inequality of `eq:unit-form-trivial`**: at the trivial pair `(id, 0)`
of the old sequence, with `V^{(n)} = id`, for `B` with values in `𝔤` vanishing off `𝖻(𝒪)` and supported, as a
function on the bonds of the layers, in `Ω_D`, and for a set `P` of plaquettes of `T^{(n)}` whose bonds are bonds of
the layer `n` in `Ω_D`, `re⟨B, Δ^{(n)}B⟩ ≥ Σ_{p ∈ P}|(∂B)(p)|² + re𝐆^{(2)}(B)`, under the conditions of
`thm:landau-operators` on the old sequence. -/
theorem unitForm_trivial_circ {L M₁ R₁ : ℕ} {ϱb ā₀ cPair c₄ cRS cDiv : ℝ}
    (hT : WalkLocal.RetainedLandauOperatorsLargeTorusTheorem hG L M₁ R₁ ϱb ā₀ cPair c₄ cRS cDiv)
    (S : SeqDom) (n : ℕ) (hn : n < S.k) (hL : S.L = L) (hM : M₁ ≤ S.L ^ S.mM) (hR : R₁ ≤ S.R)
    (hϱ : ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (ΩD : Set (Tor (ellT S.L S.mT))) (hW : (oldSeq S n).IsWide ΩD)
    (hD : ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), WalkBridge.GridDirichlet (oldSeq S n) hM hR ΩD)
    {rM : ℝ} (σ : CoordSetting G (r0 (SequenceAverages.hS S) rM) (SequenceAverages.hS S) S.mT S.k n)
    (hσ : σ.Vref = oneC)
    (B : Form1 N (nn (SequenceAverages.hS S) S.mT S.k n)) (hB : ∀ μ x, B μ x ∈ G.lie)
    (hB0 : ∀ b : Fin 4 × Site (nn (SequenceAverages.hS S) S.mT S.k n), b ∉ RetainedUnit.bO S n → B b.1 b.2 = 0)
    (hsupp : ∀ c, c ∉ BlockFormDirichlet.retainedLayerBonds (oldSeq S n) ΩD → embB S n B c = 0)
    (P : Finset (Fin 4 × Fin 4 × Site (nn (SequenceAverages.hS S) S.mT S.k n)))
    (hP : ∀ p ∈ P, p.1 < p.2.1 ∧ RetPlaq S n ΩD p.1 p.2.1 p.2.2) :
    ∑ p ∈ P, hs2 (circ B p.1 p.2.1 p.2.2) + (G2 S n oneC B).re ≤ (unitForm hG S n ΩD oneC 0 σ B).re := by
  obtain ⟨hInv, hK, hLay⟩ := trivial_landau hG hT (oldSeq S n) hL hM hR hϱ h10 ΩD hW hD
  have h1 := unitForm_trivial hG hT S n hL hM hR hϱ h10 ΩD hW hD σ hσ B hB hsupp
  have hAR := H1_oneC_mem_lie hG (oldSeq S n) ΩD hInv hLay (embB_mem_lie S n hB)
  have h2 := circ_B_le hG S n hn ΩD hB0
    (fun c hc => QH1_oneC hG (oldSeq S n) ΩD hInv hLay (embB_mem_lie S n hB) hc)
    (fun μ x => (hAR μ x).1) P hP
  have h2' : ∑ p ∈ P, hs2 (circ B p.1 p.2.1 p.2.2) ≤
      (pair2 (PairConcrete.aC (oldSeq S n))
        (D1 (PairConcrete.aC (oldSeq S n)) oneC
          (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD oneC 0 (embB S n B)))
        (D1 (PairConcrete.aC (oldSeq S n)) oneC
          (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD oneC 0 (embB S n B)))).re := h2
  linarith

end Circulations

/-! ### (U3) `𝔩` and the parts of the first order of the averages -/

section Ell

open Lattices LatticePaths MultiscaleAverages BlockPaths RelativeAverage AverageHolo
open scoped Matrix.Norms.L2Operator Matrix


/-- **`𝔩`**: `(𝔩W)(c) = L⁻⁴Σ_{x ∈ B¹(c₋)}(W̄(c₋, x) + W([x, x + c]) - W̄(c₊, x + c))`, the linear part of
`(1/i)log M(e^{iW})` at `W = 0` (`hasFDerivAt_avgM_one`). -/
def ellStep (h m k j : ℕ) : Form1 N (nn h m k j) →L[ℂ] Form1 N (nn h m k (j + 1)) :=
  ContinuousLinearMap.pi fun κ => ContinuousLinearMap.pi fun y =>
    siteL (up h m k j y) h - siteL (cPlus (up h m k j y) κ h) h + TsumL (up h m k j y) κ h

lemma cPlus_up (h m k j : ℕ) (hj : j < k) (y : Site (nn h m k (j + 1))) (κ : Fin 4) :
    cPlus (up h m k j y) κ h = up h m k j (y + unit _ κ) := by
  rw [LevelsBridge.up_add h m k j hj, up_unit, cPlus]
  unfold ofs unit
  funext σ
  by_cases hσ : σ = κ
  · subst hσ; simp
  · simp [Pi.single_apply, hσ]

/-- **`∂𝔩W = ∂TW`**: the terms `W̄` of `𝔩` form a gradient, whose circulations vanish. -/
theorem circ_ellStep (h m k j : ℕ) (hj : j < k) (W : Form1 N (nn h m k j)) (μ ν : Fin 4)
    (y : Site (nn h m k (j + 1))) : circ (ellStep h m k j W) μ ν y = circ (tstep h m k j W) μ ν y := by
  have he : ∀ κ (z : Site (nn h m k (j + 1))), ellStep h m k j W κ z =
      siteL (up h m k j z) h W - siteL (up h m k j (z + unit _ κ)) h W + tstep h m k j W κ z := fun κ z => by
    rw [← cPlus_up h m k j hj]
    simp only [ellStep, tstep, ContinuousLinearMap.pi_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply]
  have hc : y + unit _ ν + unit _ μ = y + unit _ μ + unit _ ν := add_right_comm _ _ _
  unfold circ
  rw [he μ y, he ν (y + unit _ μ), he μ (y + unit _ ν), he ν y, hc]
  generalize siteL (up h m k j y) h W = s0
  generalize siteL (up h m k j (y + unit _ μ)) h W = s1
  generalize siteL (up h m k j (y + unit _ ν)) h W = s2
  generalize siteL (up h m k j (y + unit _ μ + unit _ ν)) h W = s3
  abel

/-- **`eq:circulation-step`**: `|(∂𝔩W)(p')|² ≤ L⁻²Σ_{x ∈ B¹(y)}Σ_{p ⊂ □_x}|(∂W)(p)|²`. -/
theorem circulation_step_ell (h m k j : ℕ) (hj : j < k) (W : Form1 N (nn h m k j)) (μ ν : Fin 4)
    (y : Site (nn h m k (j + 1))) :
    hs2 (circ (ellStep h m k j W) μ ν y) ≤ (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ∑ x : Pts h,
      ∑ a ∈ Finset.range (2 * h + 1), ∑ b ∈ Finset.range (2 * h + 1),
        hs2 (circ W μ ν (ofs (up h m k j y) (offP h x) + a • unit _ μ + b • unit _ ν)) := by
  rw [circ_ellStep h m k j hj]; exact hs2_circ_tstep_le h m k j hj W μ ν y

/-- **The energy step for `𝔩`**: `Σ_{p'}|(∂𝔩W)(p')|² ≤ Σ_p|(∂W)(p)|²` in each plane. -/
theorem energy_ellStep (h m k j : ℕ) (hj : j < k) (W : Form1 N (nn h m k j)) (μ ν : Fin 4) :
    ∑ y, hs2 (circ (ellStep h m k j W) μ ν y) ≤ ∑ z, hs2 (circ W μ ν z) := by
  simp only [circ_ellStep h m k j hj]; exact energy_tstep h m k j hj W μ ν

/-- **The parts of the first order of the averages**: `W₀ = a₀A`, `W_{m+1} = 𝔩W_m`. -/
def Wl (h m k : ℕ) (a0 : ℂ) : ∀ j, Form1 N (nn h m k 0) →L[ℂ] Form1 N (nn h m k j)
  | 0 => a0 • ContinuousLinearMap.id ℂ _
  | j + 1 => (ellStep h m k j).comp (Wl h m k a0 j)

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- The averaged configurations of `e^{ia₀A}` and their linear parts at `A = 0`: `M^j(e^{ia₀A}) = id + iW_j(A) + O(A²)`. -/
theorem hasFDerivAt_Mpow_one (h m k : ℕ) (a0 : ℂ) : ∀ j,
    HasFDerivAt (fun A : Form1 N (nn h m k 0) => fun κ y =>
        ((Mpow h m k (fun _ => True) logM (moveC oneC (a0 • A)) j κ y : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
          Matrix (Fin N) (Fin N) ℂ))
      (Complex.I • Wl h m k a0 j) 0 ∧
    Mpow h m k (fun _ => True) logM (moveC oneC (a0 • (0 : Form1 N (nn h m k 0)))) j = oneC
  | 0 => by
    refine ⟨hasFDerivAt_pi'.2 fun κ => hasFDerivAt_pi'.2 fun y => ?_, by rw [smul_zero, moveC_zero]; rfl⟩
    have hv := hasFDerivAt_val_one (N := N) (n := nn h m k 0) ⟨y, κ, true⟩
    have hv' : HasFDerivAt (fun B => (((moveC (oneC (N := N)) B).val ⟨y, κ, true⟩ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ)) (Complex.I • bondL ⟨y, κ, true⟩) (a0 • (0 : Form1 N (nn h m k 0))) := by
      rw [smul_zero]; exact hv
    have hlin : HasFDerivAt (fun A : Form1 N (nn h m k 0) => a0 • A) (a0 • ContinuousLinearMap.id ℂ _) 0 :=
      ((ContinuousLinearMap.id ℂ (Form1 N (nn h m k 0))).hasFDerivAt).const_smul a0
    have hc := hv'.comp 0 hlin
    refine hc.congr_fderiv ?_
    ext1 A
    simp [Wl, bondL, evalL, smul_smul, mul_comm]
  | j + 1 => by
    obtain ⟨hD, h0⟩ := hasFDerivAt_Mpow_one h m k a0 j
    set V : Form1 N (nn h m k 0) → Form1 N (nn h m k j) := fun A κ y =>
      ((Mpow h m k (fun _ => True) logM (moveC oneC (a0 • A)) j κ y : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) with hV
    have hV0 : ∀ κ y, V 0 κ y = 1 := fun κ y => by simp only [hV, h0, oneC, Units.val_one]
    set Z : Form1 N (nn h m k 0) → Form1 N (nn h m k j) := fun A κ y => (1 / Complex.I : ℂ) • LogM (V A κ y) with hZdef
    have hZ : HasFDerivAt Z (Wl h m k a0 j) 0 := by
      refine hasFDerivAt_pi'.2 fun κ => hasFDerivAt_pi'.2 fun y => ?_
      have hc := hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hD κ) y
      have hl := (RelativeAverage.LogM_comp_one hc (hV0 κ y)).const_smul (1 / Complex.I : ℂ)
      refine hl.congr_fderiv ?_
      ext1 A
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        Pi.smul_apply, smul_smul]
      rw [show (1 / Complex.I * Complex.I : ℂ) = 1 by field_simp, one_smul]
    have hZ0 : Z 0 = 0 := by
      funext κ y; simp only [hZdef, hV0, CoreLean.LogM_one, smul_zero, Pi.zero_apply]
    -- near `A = 0` the averaged configuration is `e^{iZ(A)}`
    have hnear : ∀ᶠ A in nhds (0 : Form1 N (nn h m k 0)), ∀ κ y, ‖V A κ y - 1‖ < 1 := by
      refine Filter.eventually_all.2 fun κ => Filter.eventually_all.2 fun y => ?_
      have hcont : ContinuousAt (fun A => V A κ y) 0 :=
        (hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hD κ) y).continuousAt
      have : ∀ᶠ A in nhds (0 : Form1 N (nn h m k 0)), V A κ y ∈ Metric.ball (1 : Matrix (Fin N) (Fin N) ℂ) 1 :=
        hcont.preimage_mem_nhds (by rw [hV0]; exact Metric.ball_mem_nhds _ one_pos)
      exact this.mono fun A hA => by simpa [dist_eq_norm] using hA
    have hev : ∀ᶠ A in nhds (0 : Form1 N (nn h m k 0)),
        Mpow h m k (fun _ => True) logM (moveC oneC (a0 • A)) j = moveC oneC (Z A) := by
      refine hnear.mono fun A hA => ?_
      funext κ y
      refine Units.ext ?_
      simp only [moveC, oneC, mul_one, expU_val, hZdef, smul_smul]
      rw [show (Complex.I * (1 / Complex.I) : ℂ) = 1 by field_simp, one_smul, CoreLean.exp_LogM (hA κ y)]
    refine ⟨hasFDerivAt_pi'.2 fun κ => hasFDerivAt_pi'.2 fun y => ?_, ?_⟩
    · have hM := hasFDerivAt_avgM_one (N := N) (up h m k j y) κ h
      rw [← hZ0] at hM
      have hc := hM.comp 0 hZ
      have hev' : (fun A : Form1 N (nn h m k 0) =>
          ((avgM (moveC oneC (Z A)) (up h m k j y) κ h : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) =ᶠ[nhds 0]
          fun A => ((Mpow h m k (fun _ => True) logM (moveC oneC (a0 • A)) (j + 1) κ y : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
            Matrix (Fin N) (Fin N) ℂ) := by
        refine hev.mono fun A hA => ?_
        change _ = ((Mcfg h m k (fun _ => True) logM j (Mpow h m k (fun _ => True) logM (moveC oneC (a0 • A)) j) κ y :
          (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)
        rw [Mcfg_LogM, hA]
      refine (hc.congr_of_eventuallyEq hev'.symm).congr_fderiv ?_
      ext1 A
      simp [Wl, ellStep]
    · change Mcfg h m k (fun _ => True) logM j (Mpow h m k (fun _ => True) logM (moveC oneC (a0 • 0)) j) = oneC
      rw [h0]
      funext κ y
      rw [Mcfg_LogM, avgM_oneC]
      rfl

/-- **`lem:unit-form-trivial`(i), the parts of the first order**: `W_j`, with `W₀ = a₀A` and `W_{j+1} = 𝔩W_j`, is the
part of the first order in `A` of `(1/i)log M^j(e^{ia₀A})`. -/
theorem firstOrder_Wl (h m k : ℕ) (a0 : ℂ) (j : ℕ) :
    HasFDerivAt (fun A : Form1 N (nn h m k 0) => fun κ y => (1 / Complex.I : ℂ) •
        LogM ((Mpow h m k (fun _ => True) logM (moveC oneC (a0 • A)) j κ y : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
          Matrix (Fin N) (Fin N) ℂ))
      (Wl h m k a0 j) 0 := by
  obtain ⟨hD, h0⟩ := hasFDerivAt_Mpow_one (N := N) h m k a0 j
  refine hasFDerivAt_pi'.2 fun κ => hasFDerivAt_pi'.2 fun y => ?_
  have hc := hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hD κ) y
  have h1 : ((Mpow h m k (fun _ => True) logM (moveC oneC (a0 • (0 : Form1 N (nn h m k 0)))) j κ y :
      (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) = 1 := by rw [h0]; rfl
  have hl := (RelativeAverage.LogM_comp_one hc h1).const_smul (1 / Complex.I : ℂ)
  refine hl.congr_fderiv ?_
  ext1 A
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Pi.smul_apply, smul_smul]
  rw [show (1 / Complex.I * Complex.I : ℂ) = 1 by field_simp, one_smul]

/-- `∂TW` depends on `W` only through `∂W`. -/
lemma circ_tstep_congr (h m k j : ℕ) (hj : j < k) {W W' : Form1 N (nn h m k j)}
    (hW : ∀ μ ν z, circ W μ ν z = circ W' μ ν z) (μ ν : Fin 4) (y : Site (nn h m k (j + 1))) :
    circ (tstep h m k j W) μ ν y = circ (tstep h m k j W') μ ν y := by
  simp only [circ_tstep h m k j hj, hW]

/-- **`lem:unit-form-trivial`(i), `∂(a_nQ_n(id)A) = ∂W_n`** on the plaquettes of `T^{(n)}`. -/
theorem circ_Wq_eq_Wl (S : SeqDom) (A : Form1 N (SequenceAverages.N0 S)) :
    ∀ j ≤ S.k, ∀ μ ν y, circ (Wq S A j) μ ν y =
      circ (Wl (SequenceAverages.hS S) S.mT S.k (PairConcrete.aC S) j A) μ ν y
  | 0, _ => fun μ ν y => by
    have hW0 : Wq S A 0 = (PairConcrete.aC S) • A := by
      simp only [Wq, Qcomp_zero, LinearMap.id_apply, PairConcrete.aC, Lattices.sp, pow_zero, one_mul]
    rw [hW0]; rfl
  | j + 1, hj => fun μ ν y => by
    rw [Wq_succ, circ_tstep_congr _ _ _ j (by omega) (circ_Wq_eq_Wl S A j (by omega)) μ ν y]
    change _ = circ (ellStep _ _ _ j (Wl (SequenceAverages.hS S) S.mT S.k (PairConcrete.aC S) j A)) μ ν y
    rw [circ_ellStep _ _ _ j (by omega)]

end Ell

/-! ### (U4) `lem:unit-form-trivial`(ii): the pairs of blocks -/

section Pairs

open Lattices LatticePaths BlockPaths Cochain
open scoped Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The circulation `(∂B)(p_{μν}(z))` of an `E`-valued `1`-form. -/
def circG {n : ℕ} [NeZero n] (B : Fin 4 → Site n → E) (μ ν : Fin 4) (z : Site n) : E :=
  B μ z + B ν (z + unit n μ) - B μ (z + unit n ν) - B ν z

/-- The offsets of the box `B¹(c₋) ∪ B¹(c₊)` of a bond `c = (c₋, κ)` in the coordinates with `κ` first:
`(a, b, c, d) ∈ [0, 2L) × [0, L)³` is the point `c₋ + (a - h)e_κ + (b - h)e_{σ₁} + …`. -/
def bvec (h : ℕ) (κ : Fin 4) (a b c d : ℕ) : Fin 4 → ℤ := fun σ => (SFBounds.bx κ a b c d σ : ℤ) - h

/-- The point of the box with the coordinates `(a, b, c, d)`. -/
def bpt {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (κ : Fin 4) (a b c d : ℕ) : Site n := ofs y (bvec h κ a b c d)

/-- **The cochain of the box**: `F_i(a, b, c, d) = B(e_{σ_i}, point (a, b, c, d))`. -/
def boxF {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (κ : Fin 4) (B : Fin 4 → Site n → E) : Coch E :=
  fun i a b c d => B (Coarse.sig κ i) (bpt y h κ a b c d)

lemma bpt_mv {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (κ i : Fin 4) (a b c d : ℕ) :
    bpt y h κ (mv i a b c d).1 (mv i a b c d).2.1 (mv i a b c d).2.2.1 (mv i a b c d).2.2.2 =
      bpt y h κ a b c d + unit n (Coarse.sig κ i) := by
  have hv : bvec h κ (mv i a b c d).1 (mv i a b c d).2.1 (mv i a b c d).2.2.1 (mv i a b c d).2.2.2 =
      bvec h κ a b c d + Pi.single (Coarse.sig κ i) 1 := by
    funext σ
    simp only [bvec, Coarse.bx_mv, Pi.add_apply]
    by_cases hσ : σ = Coarse.sig κ i
    · subst hσ; simp; ring
    · simp [Function.update_of_ne hσ, Pi.single_apply, hσ]
  rw [bpt, hv, ofs_add_single, one_smul]; rfl

/-- The circulations of the cochain of the box are those of `B` at the plaquettes of the box. -/
lemma circ_boxF {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (κ : Fin 4) (B : Fin 4 → Site n → E) (i j : Fin 4)
    (a b c d : ℕ) :
    Cochain.circ (boxF y h κ B) i j a b c d =
      circG B (Coarse.sig κ i) (Coarse.sig κ j) (bpt y h κ a b c d) := by
  simp only [Cochain.circ, circG, boxF, bpt_mv]

/-! ### Sums along paths and gradients -/

/-- The value of an `E`-valued form on an oriented bond. -/
def bval {n : ℕ} [NeZero n] (B : Fin 4 → Site n → E) (b : Bond n) : E :=
  if b.pos then B b.dir b.site else -B b.dir (b.site - unit n b.dir)

/-- `B(γ)`, the sum of the values of `B` along a path. -/
def psum {n : ℕ} [NeZero n] (γ : List (Bond n)) (B : Fin 4 → Site n → E) : E := (γ.map (bval B)).sum

/-- The gradient `(df)(b) = f(b₊) - f(b₋)` on the positive bonds. -/
def grad {n : ℕ} [NeZero n] (f : Site n → E) : Fin 4 → Site n → E := fun σ z => f (z + unit n σ) - f z

omit [NormedSpace ℝ E] in
lemma bval_grad {n : ℕ} [NeZero n] (f : Site n → E) (b : Bond n) : bval (grad f) b = f b.plus - f b.site := by
  obtain ⟨z, σ, s⟩ := b
  cases s <;> simp [bval, grad, Bond.plus]

omit [NormedSpace ℝ E] in
/-- **The sums of a gradient telescope**: `(df)(γ) = f(γ₊) - f(γ₋)`. -/
lemma psum_grad {n : ℕ} [NeZero n] (f : Site n → E) :
    ∀ (γ : List (Bond n)) (z : Site n), Chain z γ → psum γ (grad f) = f (endpt z γ) - f z
  | [], z, _ => by simp [psum, endpt]
  | b :: l, z, ⟨h1, h2⟩ => by
    have ih := psum_grad f l b.plus h2
    simp only [psum] at ih ⊢
    rw [List.map_cons, List.sum_cons, ih, bval_grad, h1]
    simp only [endpt]; abel

omit [NormedSpace ℝ E] in
lemma psum_sub {n : ℕ} [NeZero n] (γ : List (Bond n)) (B B' : Fin 4 → Site n → E) :
    psum γ (fun σ z => B σ z - B' σ z) = psum γ B - psum γ B' := by
  induction γ with
  | nil => simp [psum]
  | cons b l ih =>
    simp only [psum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    have hb : bval (fun σ z => B σ z - B' σ z) b = bval B b - bval B' b := by
      obtain ⟨z, σ, s⟩ := b
      cases s <;> simp [bval]; abel
    rw [hb]; abel

omit [NormedSpace ℝ E] in
lemma norm_psum_le {n : ℕ} [NeZero n] (γ : List (Bond n)) (B : Fin 4 → Site n → E) {M : ℝ}
    (hM : ∀ b ∈ γ, ‖bval B b‖ ≤ M) : ‖psum γ B‖ ≤ γ.length * M := by
  induction γ with
  | nil => simp [psum]
  | cons b l ih =>
    simp only [psum, List.map_cons, List.sum_cons, List.length_cons] at *
    have h1 := hM b (List.mem_cons_self)
    have h2 := ih fun b' hb' => hM b' (List.mem_cons_of_mem _ hb')
    calc ‖bval B b + (l.map (bval B)).sum‖ ≤ ‖bval B b‖ + ‖(l.map (bval B)).sum‖ := norm_add_le _ _
      _ ≤ M + l.length * M := add_le_add h1 h2
      _ = ((l.length + 1 : ℕ) : ℝ) * M := by push_cast; ring

/-! ### The potential of a block -/

/-- The cube coordinates `(v_{σ₀} + h, …, v_{σ₃} + h)` of an offset, `σ_i = sig κ i`. -/
def cco (h : ℕ) (κ : Fin 4) (v : Fin 4 → ℤ) : ℕ × ℕ × ℕ × ℕ :=
  ((v (Coarse.sig κ 0) + h).toNat, (v (Coarse.sig κ 1) + h).toNat, (v (Coarse.sig κ 2) + h).toNat,
    (v (Coarse.sig κ 3) + h).toNat)

lemma bvec_cco (h : ℕ) (κ : Fin 4) {v : Fin 4 → ℤ} (hv : ∀ σ, -(h : ℤ) ≤ v σ) :
    bvec h κ (cco h κ v).1 (cco h κ v).2.1 (cco h κ v).2.2.1 (cco h κ v).2.2.2 = v := by
  funext σ
  obtain ⟨i, rfl⟩ := (Coarse.sig_bijective κ).2 σ
  simp only [bvec, Coarse.bx_sig, cco]
  have := hv (Coarse.sig κ i)
  fin_cases i <;> simp at this ⊢ <;> omega

lemma cco_bvec (h : ℕ) (κ : Fin 4) (a b c d : ℕ) : cco h κ (bvec h κ a b c d) = (a, b, c, d) := by
  simp only [cco, bvec, Coarse.bx_sig]
  simp

/-- **The potential of the block of `y'`**: `κ(z) = kap F(coordinates of z)`, the sum of `B` along the coordinate path
from the corner of the block. -/
def kapT {n : ℕ} [NeZero n] (y' : Site n) (h : ℕ) (κ : Fin 4) (B : Fin 4 → Site n → E) (z : Site n) : E :=
  kap (boxF y' h κ B) (cco h κ (AxialReference.rep y' h z)).1 (cco h κ (AxialReference.rep y' h z)).2.1
    (cco h κ (AxialReference.rep y' h z)).2.2.1 (cco h κ (AxialReference.rep y' h z)).2.2.2

omit [NormedSpace ℝ E] in
lemma kapT_bpt {n : ℕ} [NeZero n] (y' : Site n) (h : ℕ) (κ : Fin 4) (B : Fin 4 → Site n → E)
    (hn : 4 * h + 2 ≤ n) {a b c d : ℕ} (ha : a ≤ 2 * h + 1) (hb : b ≤ 2 * h + 1) (hc : c ≤ 2 * h + 1)
    (hd : d ≤ 2 * h + 1) :
    kapT y' h κ B (bpt y' h κ a b c d) = kap (boxF y' h κ B) a b c d := by
  have hr : AxialReference.rep y' h (bpt y' h κ a b c d) = bvec h κ a b c d := by
    refine AxialReference.rep_ofs y' h fun σ => ?_
    obtain ⟨i, rfl⟩ := (Coarse.sig_bijective κ).2 σ
    simp only [bvec, Coarse.bx_sig]
    fin_cases i <;> simp <;> omega
  simp only [kapT, hr, cco_bvec]

omit [NormedSpace ℝ E] in
/-- **The remainder at a bond of the block**: `B - dκ = F - dkap`. -/
lemma rem_bpt {n : ℕ} [NeZero n] (y' : Site n) (h : ℕ) (κ : Fin 4) (B : Fin 4 → Site n → E)
    (hn : 4 * h + 2 ≤ n) (i : Fin 4) {a b c d : ℕ} (ha : a + 1 ≤ 2 * h + 1) (hb : b + 1 ≤ 2 * h + 1)
    (hc : c + 1 ≤ 2 * h + 1) (hd : d + 1 ≤ 2 * h + 1) :
    B (Coarse.sig κ i) (bpt y' h κ a b c d) - grad (kapT y' h κ B) (Coarse.sig κ i) (bpt y' h κ a b c d) =
      Fh (boxF y' h κ B) i a b c d := by
  have hm := bpt_mv y' h κ i a b c d
  have hmv : (mv i a b c d).1 ≤ 2 * h + 1 ∧ (mv i a b c d).2.1 ≤ 2 * h + 1 ∧ (mv i a b c d).2.2.1 ≤ 2 * h + 1 ∧
      (mv i a b c d).2.2.2 ≤ 2 * h + 1 := by
    fin_cases i <;> simp [mv] <;> omega
  simp only [grad, ← hm]
  rw [kapT_bpt y' h κ B hn hmv.1 hmv.2.1 hmv.2.2.1 hmv.2.2.2,
    kapT_bpt y' h κ B hn (a := a) (b := b) (c := c) (d := d) (by omega) (by omega) (by omega) (by omega)]
  simp only [Fh, boxF, mv]

/-! ### The means along the paths of `𝐆(y, x)` -/

/-- **`B̄(y, x) = |𝐆(y, x)|⁻¹Σ_{Γ ∈ 𝐆(y, x)}B(Γ)`** for an `E`-valued form. -/
def Bbar {n : ℕ} [NeZero n] (B : Fin 4 → Site n → E) (y' : Site n) (h : ℕ) (x : Pts h) : E :=
  ((RelativeAverage.nG h x : ℝ))⁻¹ •
    ∑ i, psum (stair y' (offP h x) (ordG h x (RelativeAverage.enumG h x i)) 0) B

omit [NormedSpace ℝ E] in
/-- The bonds of the paths of `𝐆(y, x)` lie in the block `B¹(y)`. -/
lemma stair_bond {n : ℕ} [NeZero n] (y' : Site n) (h : ℕ) (x : Pts h) (Γ : Ords (offP h x)) {t : Bond n}
    (ht : t ∈ stair y' (offP h x) (ordG h x Γ) 0) :
    ∃ v v', AxialReference.InM h v ∧ AxialReference.InM h v' ∧ t.site = ofs y' v ∧ t.plus = ofs y' v' := by
  have hnd : (ordG h x Γ).Nodup := (ordG_perm h x Γ).nodup_iff.2 (by decide)
  obtain ⟨v, v', hv, hv', hs, hp⟩ := mem_stair y' (offP h x) (ordG h x Γ) 0 hnd t ht
  have hm := offP_inM h x
  have key : ∀ w, Partial 0 (offP h x) (ordG h x Γ) w → AxialReference.InM h w := fun w hw σ => by
    obtain ⟨h1, h2⟩ := hw σ
    obtain ⟨a1, a2⟩ := hm σ
    by_cases hσ : σ ∈ ordG h x Γ
    · have := h2 hσ; simp only [Pi.zero_apply, sub_zero] at this; unfold LatticePaths.Btw at this; omega
    · have := h1 hσ; simp only [Pi.zero_apply] at this; omega
  exact ⟨v, v', key v hv, key v' hv', hs, hp⟩

lemma le_sum4 {f : ℕ → ℕ → ℕ → ℕ → ℝ} (hf : ∀ a b c d, 0 ≤ f a b c d) {m0 m1 m2 m3 a b c d : ℕ}
    (ha : a < m0) (hb : b < m1) (hc : c < m2) (hd : d < m3) :
    f a b c d ≤ ∑ a' ∈ Finset.range m0, ∑ b' ∈ Finset.range m1, ∑ c' ∈ Finset.range m2, ∑ d' ∈ Finset.range m3,
      f a' b' c' d' := by
  have h4 : f a b c d ≤ ∑ d' ∈ Finset.range m3, f a b c d' :=
    Finset.single_le_sum (f := fun d' => f a b c d') (fun _ _ => hf _ _ _ _) (Finset.mem_range.2 hd)
  have h3 : ∑ d' ∈ Finset.range m3, f a b c d' ≤ ∑ c' ∈ Finset.range m2, ∑ d' ∈ Finset.range m3, f a b c' d' :=
    Finset.single_le_sum (f := fun c' => ∑ d' ∈ Finset.range m3, f a b c' d')
      (fun _ _ => Finset.sum_nonneg fun _ _ => hf _ _ _ _) (Finset.mem_range.2 hc)
  have h2 : ∑ c' ∈ Finset.range m2, ∑ d' ∈ Finset.range m3, f a b c' d' ≤
      ∑ b' ∈ Finset.range m1, ∑ c' ∈ Finset.range m2, ∑ d' ∈ Finset.range m3, f a b' c' d' :=
    Finset.single_le_sum (f := fun b' => ∑ c' ∈ Finset.range m2, ∑ d' ∈ Finset.range m3, f a b' c' d')
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hf _ _ _ _) (Finset.mem_range.2 hb)
  have h1 : ∑ b' ∈ Finset.range m1, ∑ c' ∈ Finset.range m2, ∑ d' ∈ Finset.range m3, f a b' c' d' ≤
      ∑ a' ∈ Finset.range m0, ∑ b' ∈ Finset.range m1, ∑ c' ∈ Finset.range m2, ∑ d' ∈ Finset.range m3,
        f a' b' c' d' :=
    Finset.single_le_sum (f := fun a' => ∑ b' ∈ Finset.range m1, ∑ c' ∈ Finset.range m2,
      ∑ d' ∈ Finset.range m3, f a' b' c' d')
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hf _ _ _ _)
      (Finset.mem_range.2 ha)
  linarith

omit [NormedSpace ℝ E] in
/-- A single bond of the cube in the sum `Σ_{bonds}‖G‖²`. -/
lemma term_le_Bsum (G : Coch E) (L : ℕ) (i : Fin 4) {a b c d : ℕ}
    (hi : (if i = 0 then a else if i = 1 then b else if i = 2 then c else d) + 1 < L)
    (ha : a < L) (hb : b < L) (hc : c < L) (hd : d < L) : ‖G i a b c d‖ ^ 2 ≤ Bsum G (cub L) := by
  unfold Bsum
  simp only [cub]
  have n0 : 0 ≤ ∑ a ∈ Finset.range (L - 1), ∑ b ∈ Finset.range (L), ∑ c ∈ Finset.range (L),
      ∑ d ∈ Finset.range (L), ‖G 0 a b c d‖ ^ 2 := by positivity
  have n1 : 0 ≤ ∑ a ∈ Finset.range (L), ∑ b ∈ Finset.range (L - 1), ∑ c ∈ Finset.range (L),
      ∑ d ∈ Finset.range (L), ‖G 1 a b c d‖ ^ 2 := by positivity
  have n2 : 0 ≤ ∑ a ∈ Finset.range (L), ∑ b ∈ Finset.range (L), ∑ c ∈ Finset.range (L - 1),
      ∑ d ∈ Finset.range (L), ‖G 2 a b c d‖ ^ 2 := by positivity
  have n3 : 0 ≤ ∑ a ∈ Finset.range (L), ∑ b ∈ Finset.range (L), ∑ c ∈ Finset.range (L),
      ∑ d ∈ Finset.range (L - 1), ‖G 3 a b c d‖ ^ 2 := by positivity
  fin_cases i
  · have := le_sum4 (f := fun a b c d => ‖G 0 a b c d‖ ^ 2) (fun _ _ _ _ => by positivity)
      (m0 := L - 1) (m1 := L) (m2 := L) (m3 := L) (a := a) (b := b) (c := c) (d := d)
      (by simp at hi; omega) hb hc hd
    change ‖G 0 a b c d‖ ^ 2 ≤ _; linarith
  · have := le_sum4 (f := fun a b c d => ‖G 1 a b c d‖ ^ 2) (fun _ _ _ _ => by positivity)
      (m0 := L) (m1 := L - 1) (m2 := L) (m3 := L) (a := a) (b := b) (c := c) (d := d)
      ha (by simp at hi; omega) hc hd
    change ‖G 1 a b c d‖ ^ 2 ≤ _; linarith
  · have := le_sum4 (f := fun a b c d => ‖G 2 a b c d‖ ^ 2) (fun _ _ _ _ => by positivity)
      (m0 := L) (m1 := L) (m2 := L - 1) (m3 := L) (a := a) (b := b) (c := c) (d := d)
      ha hb (by simp at hi; omega) hd
    change ‖G 2 a b c d‖ ^ 2 ≤ _; linarith
  · have := le_sum4 (f := fun a b c d => ‖G 3 a b c d‖ ^ 2) (fun _ _ _ _ => by positivity)
      (m0 := L) (m1 := L) (m2 := L) (m3 := L - 1) (a := a) (b := b) (c := c) (d := d)
      ha hb hc (by simp at hi; omega)
    change ‖G 3 a b c d‖ ^ 2 ≤ _; linarith

/-- The remainder `B - dκ` of the block of `y'`. -/
def remB {n : ℕ} [NeZero n] (y' : Site n) (h : ℕ) (κ : Fin 4) (B : Fin 4 → Site n → E) : Fin 4 → Site n → E :=
  fun σ z => B σ z - grad (kapT y' h κ B) σ z

omit [NormedSpace ℝ E] in
lemma ofs_inj_block {n : ℕ} [NeZero n] (y' : Site n) (h : ℕ) (hn : 4 * h + 2 ≤ n) {w w' : Fin 4 → ℤ}
    (hw : ∀ σ, -(h : ℤ) ≤ w σ ∧ w σ ≤ h + 1) (hw' : ∀ σ, -(h : ℤ) ≤ w' σ ∧ w' σ ≤ h + 1)
    (e : ofs y' w = ofs y' w') : w = w' := by
  have r1 := AxialReference.rep_ofs y' h (v := w) fun σ => ⟨(hw σ).1, by have := (hw σ).2; omega⟩
  have r2 := AxialReference.rep_ofs y' h (v := w') fun σ => ⟨(hw' σ).1, by have := (hw' σ).2; omega⟩
  rw [← r1, ← r2, e]

omit [NormedSpace ℝ E] in
/-- **The remainder on a bond of the block is bounded by the remainder energy of the cube.** -/
lemma bval_remB_le {n : ℕ} [NeZero n] (y' : Site n) (h : ℕ) (κ : Fin 4) (B : Fin 4 → Site n → E)
    (hn : 4 * h + 2 ≤ n) {t : Bond n} {v v' : Fin 4 → ℤ} (hv : AxialReference.InM h v)
    (hv' : AxialReference.InM h v') (hs : t.site = ofs y' v) (hp : t.plus = ofs y' v') :
    ‖bval (remB y' h κ B) t‖ ^ 2 ≤ Bsum (Fh (boxF y' h κ B)) (cub (2 * h + 1)) := by
  obtain ⟨z, σ, s⟩ := t
  obtain ⟨i, rfl⟩ := (Coarse.sig_bijective κ).2 σ
  have key : ∀ w w' : Fin 4 → ℤ, AxialReference.InM h w → AxialReference.InM h w' →
      ofs y' w' = ofs y' w + unit n (Coarse.sig κ i) →
      remB y' h κ B (Coarse.sig κ i) (ofs y' w) = Fh (boxF y' h κ B) i (cco h κ w).1 (cco h κ w).2.1
        (cco h κ w).2.2.1 (cco h κ w).2.2.2 ∧
      ‖Fh (boxF y' h κ B) i (cco h κ w).1 (cco h κ w).2.1 (cco h κ w).2.2.1 (cco h κ w).2.2.2‖ ^ 2 ≤
        Bsum (Fh (boxF y' h κ B)) (cub (2 * h + 1)) := by
    intro w w' hw hw' e
    have hww : w' = w + Pi.single (Coarse.sig κ i) 1 := by
      refine ofs_inj_block y' h hn (fun σ => ⟨(hw' σ).1, by have := (hw' σ).2; omega⟩) (fun σ => ?_) ?_
      · by_cases hσ : σ = Coarse.sig κ i
        · subst hσ; simp; have := hw (Coarse.sig κ i); omega
        · simp [Pi.single_apply, hσ]; have := hw σ; omega
      · rw [e, ofs_add_single, one_smul]
    have hwi : w (Coarse.sig κ i) + 1 ≤ h := by
      have := (hw' (Coarse.sig κ i)).2; rw [hww] at this; simpa using this
    have hc : ∀ j : Fin 4, (w (Coarse.sig κ j) + h).toNat ≤ 2 * h := fun j => by
      have := hw (Coarse.sig κ j); omega
    have hz : ofs y' w = bpt y' h κ (cco h κ w).1 (cco h κ w).2.1 (cco h κ w).2.2.1 (cco h κ w).2.2.2 := by
      rw [bpt, bvec_cco h κ fun σ => (hw σ).1]
    refine ⟨?_, ?_⟩
    · rw [hz]
      exact rem_bpt y' h κ B hn i (by have := hc 0; simp only [cco]; omega) (by have := hc 1; simp only [cco]; omega)
        (by have := hc 2; simp only [cco]; omega) (by have := hc 3; simp only [cco]; omega)
    · refine term_le_Bsum _ _ i ?_ ?_ ?_ ?_ ?_
      · have hi' : ((w (Coarse.sig κ i) + h).toNat) + 1 < 2 * h + 1 := by
          have := hw (Coarse.sig κ i); omega
        fin_cases i <;> simpa [cco] using hi'
      all_goals simp only [cco]
      · have := hc 0; omega
      · have := hc 1; omega
      · have := hc 2; omega
      · have := hc 3; omega
  cases s
  · -- a negative bond: `b₊ = z - e_σ`
    have hp' : ofs y' v = ofs y' v' + unit n (Coarse.sig κ i) := by
      rw [← hs, ← hp]; simp [Bond.plus]
    obtain ⟨h1, h2⟩ := key v' v hv' hv hp'
    simp only [bval, Bool.false_eq_true, ↓reduceIte, norm_neg]
    have hz' : z - unit n (Coarse.sig κ i) = ofs y' v' := by rw [← hp]; simp [Bond.plus]
    rw [hz', h1]; exact h2
  · have hp' : ofs y' v' = ofs y' v + unit n (Coarse.sig κ i) := by
      rw [← hs, ← hp]; simp [Bond.plus]
    obtain ⟨h1, h2⟩ := key v v' hv hv' hp'
    simp only [bval, ↓reduceIte]
    have hz' : z = ofs y' v := hs
    rw [hz', h1]; exact h2

lemma length_stair_le {n : ℕ} [NeZero n] (y' : Site n) (h : ℕ) (x : Pts h) (Γ : Ords (offP h x)) :
    ((stair y' (offP h x) (ordG h x Γ) 0).length : ℝ) ≤ 4 * h := by
  rw [length_stair]
  have hp := (ordG_perm h x Γ).map (fun σ => (offP h x σ).natAbs)
  rw [hp.sum_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  push_cast
  have := fun σ => AxialReference.natAbs_le (offP_inM h x) σ
  linarith [this 0, this 1, this 2, this 3]

omit [NormedSpace ℝ E] in
/-- **The sums along the paths of `𝐆(y, x)` are the differences of the potential up to the remainders.** -/
lemma psum_stair_kap {n : ℕ} [NeZero n] (y' : Site n) (h : ℕ) (κ : Fin 4) (B : Fin 4 → Site n → E)
    (hn : 4 * h + 2 ≤ n) (x : Pts h) (Γ : Ords (offP h x)) :
    ‖psum (stair y' (offP h x) (ordG h x Γ) 0) B -
        (kapT y' h κ B (ofs y' (offP h x)) - kapT y' h κ B y')‖ ≤
      4 * h * Real.sqrt (Bsum (Fh (boxF y' h κ B)) (cub (2 * h + 1))) := by
  set γ := stair y' (offP h x) (ordG h x Γ) 0 with hγ
  obtain ⟨hc, he⟩ := chain_endpt_stair y' (offP h x) (ordG h x Γ) 0
  rw [ofs_zero, zero_add, offs_perm _ (ordG_perm h x Γ)] at he
  rw [ofs_zero] at hc
  have hg := psum_grad (kapT y' h κ B) γ y' hc
  rw [he] at hg
  have hr := psum_sub γ B (grad (kapT y' h κ B))
  have e : psum γ B - (kapT y' h κ B (ofs y' (offP h x)) - kapT y' h κ B y') = psum γ (remB y' h κ B) := by
    rw [← hg]; exact hr.symm
  rw [e]
  refine (norm_psum_le γ _ (M := Real.sqrt (Bsum (Fh (boxF y' h κ B)) (cub (2 * h + 1)))) fun t ht => ?_).trans ?_
  · obtain ⟨v, v', hv, hv', hs, hp⟩ := stair_bond y' h x Γ ht
    exact Real.le_sqrt_of_sq_le (bval_remB_le y' h κ B hn hv hv' hs hp)
  · exact mul_le_mul_of_nonneg_right (length_stair_le y' h x Γ) (Real.sqrt_nonneg _)

/-- **`B̄(y', x) = κ(x) - κ(y')` up to the remainders.** -/
lemma Bbar_kap {n : ℕ} [NeZero n] (y' : Site n) (h : ℕ) (κ : Fin 4) (B : Fin 4 → Site n → E)
    (hn : 4 * h + 2 ≤ n) (x : Pts h) :
    ‖Bbar B y' h x - (kapT y' h κ B (ofs y' (offP h x)) - kapT y' h κ B y')‖ ≤
      4 * h * Real.sqrt (Bsum (Fh (boxF y' h κ B)) (cub (2 * h + 1))) := by
  set D := kapT y' h κ B (ofs y' (offP h x)) - kapT y' h κ B y' with hD
  set R := 4 * (h : ℝ) * Real.sqrt (Bsum (Fh (boxF y' h κ B)) (cub (2 * h + 1))) with hR
  have hk : (0 : ℝ) < RelativeAverage.nG h x := by exact_mod_cast card_ords_pos _
  have e : Bbar B y' h x - D = ((RelativeAverage.nG h x : ℝ))⁻¹ •
      ∑ i, (psum (stair y' (offP h x) (ordG h x (RelativeAverage.enumG h x i)) 0) B - D) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_sub, Bbar,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
  rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hk.le)]
  calc ((RelativeAverage.nG h x : ℝ))⁻¹ *
        ‖∑ i, (psum (stair y' (offP h x) (ordG h x (RelativeAverage.enumG h x i)) 0) B - D)‖
      ≤ ((RelativeAverage.nG h x : ℝ))⁻¹ * ∑ _i : Fin (RelativeAverage.nG h x), R :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
          psum_stair_kap y' h κ B hn x _)) (inv_nonneg.2 hk.le)
    _ = R := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hk.ne', one_mul]

/-- The point of `B¹(y')` with the cube coordinates `(a, b, c, d)`. -/
def ptOf (h : ℕ) (κ : Fin 4) (a b c d : ℕ) : Pts h :=
  fun σ => ⟨SFBounds.bx κ a b c d σ % (2 * h + 1), Nat.mod_lt _ (by omega)⟩

lemma offP_ptOf (h : ℕ) (κ : Fin 4) {a b c d : ℕ} (ha : a < 2 * h + 1) (hb : b < 2 * h + 1)
    (hc : c < 2 * h + 1) (hd : d < 2 * h + 1) : offP h (ptOf h κ a b c d) = bvec h κ a b c d := by
  funext σ
  obtain ⟨i, rfl⟩ := (Coarse.sig_bijective κ).2 σ
  simp only [offP, ptOf, bvec, Coarse.bx_sig]
  fin_cases i <;> simp [Nat.mod_eq_of_lt, ha, hb, hc, hd]

lemma kap_sub_le {n : ℕ} [NeZero n] (y' : Site n) (h : ℕ) (κ : Fin 4) (B : Fin 4 → Site n → E)
    (hn : 4 * h + 2 ≤ n) {a b c d : ℕ} (ha : a < 2 * h + 1) (hb : b < 2 * h + 1) (hc : c < 2 * h + 1)
    (hd : d < 2 * h + 1) :
    ‖kap (boxF y' h κ B) a b c d - kapT y' h κ B y'‖ ≤
      Real.sqrt (∑ x : Pts h, ‖Bbar B y' h x‖ ^ 2) +
        4 * h * Real.sqrt (Bsum (Fh (boxF y' h κ B)) (cub (2 * h + 1))) := by
  have hx := Bbar_kap y' h κ B hn (ptOf h κ a b c d)
  rw [offP_ptOf h κ ha hb hc hd, ← bpt, kapT_bpt y' h κ B hn ha.le hb.le hc.le hd.le] at hx
  have hb1 : ‖Bbar B y' h (ptOf h κ a b c d)‖ ≤ Real.sqrt (∑ x : Pts h, ‖Bbar B y' h x‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun x => ‖Bbar B y' h x‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ _))
  calc ‖kap (boxF y' h κ B) a b c d - kapT y' h κ B y'‖
      = ‖Bbar B y' h (ptOf h κ a b c d) - (Bbar B y' h (ptOf h κ a b c d) -
          (kap (boxF y' h κ B) a b c d - kapT y' h κ B y'))‖ := by congr 1; abel
    _ ≤ ‖Bbar B y' h (ptOf h κ a b c d)‖ + ‖Bbar B y' h (ptOf h κ a b c d) -
          (kap (boxF y' h κ B) a b c d - kapT y' h κ B y')‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add hb1 hx

/-- **A bond of the cube**: `‖B(b)‖² ≤ 8Σ_x‖B̄(y', x)‖² + 2(1 + 8h)²Σ‖F - dκ‖²`. -/
lemma inside_le {n : ℕ} [NeZero n] (y' : Site n) (h : ℕ) (κ : Fin 4) (B : Fin 4 → Site n → E)
    (hn : 4 * h + 2 ≤ n) (i : Fin 4) {a b c d : ℕ}
    (hi : (if i = 0 then a else if i = 1 then b else if i = 2 then c else d) + 1 < 2 * h + 1)
    (ha : a < 2 * h + 1) (hb : b < 2 * h + 1) (hc : c < 2 * h + 1) (hd : d < 2 * h + 1) :
    ‖boxF y' h κ B i a b c d‖ ^ 2 ≤ 8 * ∑ x : Pts h, ‖Bbar B y' h x‖ ^ 2 +
      2 * (1 + 8 * h) ^ 2 * Bsum (Fh (boxF y' h κ B)) (cub (2 * h + 1)) := by
  set F := boxF y' h κ B with hF
  set SB := ∑ x : Pts h, ‖Bbar B y' h x‖ ^ 2 with hSB
  set BF := Bsum (Fh F) (cub (2 * h + 1)) with hBF
  have hSB0 : 0 ≤ SB := by positivity
  have hBF0 : 0 ≤ BF := by simp only [hBF, Bsum]; positivity
  have hmv : (mv i a b c d).1 < 2 * h + 1 ∧ (mv i a b c d).2.1 < 2 * h + 1 ∧ (mv i a b c d).2.2.1 < 2 * h + 1 ∧
      (mv i a b c d).2.2.2 < 2 * h + 1 := by
    fin_cases i <;> simp [mv] at hi ⊢ <;> omega
  have e1 : F i a b c d = Fh F i a b c d +
      ((kap F (mv i a b c d).1 (mv i a b c d).2.1 (mv i a b c d).2.2.1 (mv i a b c d).2.2.2 - kapT y' h κ B y') -
        (kap F a b c d - kapT y' h κ B y')) := by
    simp only [Fh, mv]; abel
  have k1 := kap_sub_le y' h κ B hn hmv.1 hmv.2.1 hmv.2.2.1 hmv.2.2.2
  have k2 := kap_sub_le y' h κ B hn ha hb hc hd
  have hFh : ‖Fh F i a b c d‖ ≤ Real.sqrt BF :=
    Real.le_sqrt_of_sq_le (term_le_Bsum _ _ i hi ha hb hc hd)
  have hn1 : ‖F i a b c d‖ ≤ 2 * Real.sqrt SB + (1 + 8 * h) * Real.sqrt BF := by
    rw [e1]
    calc _ ≤ ‖Fh F i a b c d‖ + (‖kap F (mv i a b c d).1 (mv i a b c d).2.1 (mv i a b c d).2.2.1
          (mv i a b c d).2.2.2 - kapT y' h κ B y'‖ + ‖kap F a b c d - kapT y' h κ B y'‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
      _ ≤ Real.sqrt BF + ((Real.sqrt SB + 4 * h * Real.sqrt BF) + (Real.sqrt SB + 4 * h * Real.sqrt BF)) :=
          add_le_add hFh (add_le_add k1 k2)
      _ = _ := by ring
  have hs1 := Real.sq_sqrt hSB0
  have hs2 := Real.sq_sqrt hBF0
  calc ‖F i a b c d‖ ^ 2 ≤ (2 * Real.sqrt SB + (1 + 8 * h) * Real.sqrt BF) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn1 2
    _ ≤ 2 * (2 * Real.sqrt SB) ^ 2 + 2 * ((1 + 8 * h) * Real.sqrt BF) ^ 2 := by
        nlinarith [sq_nonneg (2 * Real.sqrt SB - (1 + 8 * h) * Real.sqrt BF)]
    _ = 8 * SB + 2 * (1 + 8 * h) ^ 2 * BF := by rw [mul_pow, mul_pow, hs1, hs2]; ring

/-- **The bonds of a block**: `Σ_{b ⊂ B¹(y')}‖B(b)‖² ≤ 1536L¹¹(Σ_{p ⊂ B¹(y')}‖∂B(p)‖² + Σ_x‖B̄(y', x)‖²)`. -/
theorem blk_bound {n : ℕ} [NeZero n] (y' : Site n) (h : ℕ) (κ : Fin 4) (B : Fin 4 → Site n → E)
    (hn : 4 * h + 2 ≤ n) :
    Bsum (boxF y' h κ B) (cub (2 * h + 1)) ≤ 1536 * ((2 * h + 1 : ℕ) : ℝ) ^ 11 *
      (Ptot (boxF y' h κ B) (cub (2 * h + 1)) + ∑ x : Pts h, ‖Bbar B y' h x‖ ^ 2) := by
  set L := 2 * h + 1 with hL
  set F := boxF y' h κ B with hF
  set SB := ∑ x : Pts h, ‖Bbar B y' h x‖ ^ 2 with hSB
  set BF := Bsum (Fh F) (cub L) with hBF
  set K := 8 * SB + 2 * (1 + 8 * (h : ℝ)) ^ 2 * BF with hK
  have hSB0 : 0 ≤ SB := by positivity
  have hP0 : 0 ≤ Ptot F (cub L) := by
    have := plaq_nonneg F (cub L)
    unfold Ptot; linarith [this 0 1, this 0 2, this 0 3, this 1 2, this 1 3, this 2 3]
  have hL1 : (1 : ℝ) ≤ L := by simp only [hL]; push_cast; linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  have hpoin : BF ≤ 12 * L * (L * L * L * L) * Ptot F (cub L) := by
    have := poincare_box F (cub L) (m := L) fun _ => le_rfl
    simpa [cub] using this
  have hbonds : Bsum F (cub L) ≤ 4 * (L : ℝ) ^ 4 * K := by
    unfold Bsum
    simp only [cub]
    have t0 := sum4_le_const (m0 := L - 1) (m1 := L) (m2 := L) (m3 := L) (fun a b c d => ‖F 0 a b c d‖ ^ 2)
      (B := K) fun a ha b hb c hc d hd => inside_le y' h κ B hn 0 (by simp; omega) (by omega) hb hc hd
    have t1 := sum4_le_const (m0 := L) (m1 := L - 1) (m2 := L) (m3 := L) (fun a b c d => ‖F 1 a b c d‖ ^ 2)
      (B := K) fun a ha b hb c hc d hd => inside_le y' h κ B hn 1 (by simp; omega) ha (by omega) hc hd
    have t2 := sum4_le_const (m0 := L) (m1 := L) (m2 := L - 1) (m3 := L) (fun a b c d => ‖F 2 a b c d‖ ^ 2)
      (B := K) fun a ha b hb c hc d hd => inside_le y' h κ B hn 2 (by simp; omega) ha hb (by omega) hd
    have t3 := sum4_le_const (m0 := L) (m1 := L) (m2 := L) (m3 := L - 1) (fun a b c d => ‖F 3 a b c d‖ ^ 2)
      (B := K) fun a ha b hb c hc d hd => inside_le y' h κ B hn 3 (by simp; omega) ha hb hc (by omega)
    have hK0 : 0 ≤ K := by
      have : 0 ≤ BF := by simp only [hBF, Bsum]; positivity
      positivity
    have hc1 : ((L - 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
    have e : (L : ℝ) ^ 4 = L * L * L * L := by ring
    have h0 : ((L - 1 : ℕ) : ℝ) * L * L * L * K ≤ L * L * L * L * K := by
      have := mul_le_mul_of_nonneg_right hc1 (show (0 : ℝ) ≤ L * L * L * K by positivity)
      nlinarith
    have h1 : (L : ℝ) * ((L - 1 : ℕ) : ℝ) * L * L * K ≤ L * L * L * L * K := by nlinarith
    have h2 : (L : ℝ) * L * ((L - 1 : ℕ) : ℝ) * L * K ≤ L * L * L * L * K := by nlinarith
    have h3 : (L : ℝ) * L * L * ((L - 1 : ℕ) : ℝ) * K ≤ L * L * L * L * K := by nlinarith
    linarith
  have h8 : (1 + 8 * (h : ℝ)) ≤ 4 * L := by simp only [hL]; push_cast; linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  have h8' : (1 + 8 * (h : ℝ)) ^ 2 ≤ 16 * (L : ℝ) ^ 2 := by
    have : 0 ≤ 1 + 8 * (h : ℝ) := by positivity
    nlinarith
  calc Bsum F (cub L) ≤ 4 * (L : ℝ) ^ 4 * K := hbonds
    _ ≤ 4 * (L : ℝ) ^ 4 * (8 * SB + 2 * (16 * (L : ℝ) ^ 2) * (12 * L * (L * L * L * L) * Ptot F (cub L))) := by
        have hBF0 : 0 ≤ BF := by simp only [hBF, Bsum]; positivity
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simp only [hK]
        have := mul_le_mul h8' hpoin hBF0 (by positivity)
        nlinarith
    _ ≤ 1536 * (L : ℝ) ^ 11 * (Ptot F (cub L) + SB) := by
        have hL4 : (32 : ℝ) * L ^ 4 ≤ 1536 * L ^ 11 := by
          have : (L : ℝ) ^ 4 ≤ L ^ 11 := pow_le_pow_right₀ hL1 (by norm_num)
          nlinarith
        nlinarith

/-! ### The pair of blocks -/

omit [NormedSpace ℝ E] in
/-- The block `B¹(c₊)` is the cube of the shifted centre `c₋ + Le_κ`. -/
lemma shG_boxF {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (κ : Fin 4) (B : Fin 4 → Site n → E) :
    shG (2 * h + 1) (boxF y h κ B) = boxF (y + (2 * h + 1) • unit n κ) h κ B := by
  funext i a b c d
  simp only [shG, boxF, bpt]
  congr 1
  have hv : bvec h κ (a + (2 * h + 1)) b c d = bvec h κ a b c d + Pi.single κ ((2 * h + 1 : ℕ) : ℤ) := by
    funext σ
    simp only [bvec, Coarse.bx_update0, SFBounds.bx_same, Pi.add_apply]
    by_cases hσ : σ = κ
    · subst hσ; simp [SFBounds.bx_same]; ring
    · simp [Function.update_of_ne hσ, Pi.single_apply, hσ]
  rw [hv, ofs_add_single, natCast_zsmul]
  unfold ofs; abel

/-- The cube coordinates `(x_{σ₀}, …, x_{σ₃})` of a point of a block. -/
def coordsOf (h : ℕ) (κ : Fin 4) (x : Pts h) : ℕ × ℕ × ℕ × ℕ :=
  ((x (Coarse.sig κ 0) : ℕ), (x (Coarse.sig κ 1) : ℕ), (x (Coarse.sig κ 2) : ℕ), (x (Coarse.sig κ 3) : ℕ))

omit [NormedSpace ℝ E] in
/-- **The sum over a block as the sum over its cube coordinates.** -/
lemma sum_pts_cube (h : ℕ) (κ : Fin 4) (f : Pts h → E) :
    ∑ x : Pts h, f x = ∑ a ∈ Finset.range (2 * h + 1), ∑ b ∈ Finset.range (2 * h + 1),
      ∑ c ∈ Finset.range (2 * h + 1), ∑ d ∈ Finset.range (2 * h + 1), f (ptOf h κ a b c d) := by
  have hR : ∑ a ∈ Finset.range (2 * h + 1), ∑ b ∈ Finset.range (2 * h + 1), ∑ c ∈ Finset.range (2 * h + 1),
      ∑ d ∈ Finset.range (2 * h + 1), f (ptOf h κ a b c d) =
      ∑ p ∈ Finset.range (2 * h + 1) ×ˢ (Finset.range (2 * h + 1) ×ˢ (Finset.range (2 * h + 1) ×ˢ
        Finset.range (2 * h + 1))), f (ptOf h κ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    rw [Finset.sum_product]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_product]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_product]
  rw [hR]
  symm
  refine Finset.sum_nbij' (fun p => ptOf h κ p.1 p.2.1 p.2.2.1 p.2.2.2) (coordsOf h κ)
    (fun _ _ => Finset.mem_univ _) (fun x _ => ?_) (fun p hp => ?_) (fun x _ => ?_) (fun _ _ => rfl)
  · simp only [coordsOf, Finset.mem_product, Finset.mem_range]
    exact ⟨(x _).isLt, (x _).isLt, (x _).isLt, (x _).isLt⟩
  · simp only [Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨ha, hb, hc, hd⟩ := hp
    simp only [coordsOf, ptOf, Coarse.bx_sig]
    simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd]
  · funext σ
    obtain ⟨i, rfl⟩ := (Coarse.sig_bijective κ).2 σ
    apply Fin.ext
    simp only [ptOf, coordsOf, Coarse.bx_sig]
    fin_cases i <;> simp [Nat.mod_eq_of_lt (x _).isLt]

/-- `W([z, z + Le_κ])`, the sum along the straight path of `L` bonds. -/
def segG {n : ℕ} [NeZero n] (L : ℕ) (B : Fin 4 → Site n → E) (κ : Fin 4) (z : Site n) : E :=
  ∑ t ∈ Finset.range L, B κ (z + t • unit n κ)

/-- **`(𝔮B)(c) = L⁻⁴Σ_{x ∈ B¹(c₋)}B([x, x + c])`**. -/
def qG {n : ℕ} [NeZero n] (B : Fin 4 → Site n → E) (y : Site n) (h : ℕ) (κ : Fin 4) : E :=
  (((2 * h + 1 : ℕ) : ℝ) ^ 4)⁻¹ • ∑ x : Pts h, segG (2 * h + 1) B κ (ofs y (offP h x))

/-- **`(𝔩B)(c) = L⁻⁴Σ_{x ∈ B¹(c₋)}(B̄(c₋, x) + B([x, x + c]) - B̄(c₊, x + c))`**. -/
def ellG {n : ℕ} [NeZero n] (B : Fin 4 → Site n → E) (y : Site n) (h : ℕ) (κ : Fin 4) : E :=
  (((2 * h + 1 : ℕ) : ℝ) ^ 4)⁻¹ • ∑ x : Pts h, (Bbar B y h x + segG (2 * h + 1) B κ (ofs y (offP h x)) -
    Bbar B (y + (2 * h + 1) • unit n κ) h x)

omit [NormedSpace ℝ E] in
lemma bpt_add_t {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (κ : Fin 4) (a t b c d : ℕ) :
    bpt y h κ (a + t) b c d = bpt y h κ a b c d + t • unit n κ := by
  simp only [bpt]
  have hv : bvec h κ (a + t) b c d = bvec h κ a b c d + Pi.single κ (t : ℤ) := by
    funext σ
    simp only [bvec, Coarse.bx_update0, SFBounds.bx_same, Pi.add_apply]
    by_cases hσ : σ = κ
    · subst hσ; simp [SFBounds.bx_same]; ring
    · simp [Function.update_of_ne hσ, Pi.single_apply, hσ]
  rw [hv, ofs_add_single, natCast_zsmul]

/-- `L²‖boxMean‖² = ‖(𝔮B)(c)‖²`: the mean of the cochain along the straight paths is `L⁻¹𝔮`. -/
lemma boxMean_eq {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (κ : Fin 4) (B : Fin 4 → Site n → E) :
    SFComponents.boxMean (2 * h + 1) (fun a b c d => boxF y h κ B 0 a b c d) =
      ((2 * h + 1 : ℕ) : ℝ)⁻¹ • qG B y h κ := by
  set L := 2 * h + 1 with hL
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  have hsum : ∑ i ∈ SFComponents.Iq L, boxF y h κ B 0 (i.1 + i.2.2.2.2) i.2.1 i.2.2.1 i.2.2.2.1 =
      ∑ x : Pts h, segG L B κ (ofs y (offP h x)) := by
    rw [sum_pts_cube h κ]
    simp only [SFComponents.Iq, Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc =>
      Finset.sum_congr rfl fun d hd => ?_
    simp only [Finset.mem_range] at ha hb hc hd
    simp only [segG, boxF, Coarse.sig_zero, bpt_add_t]
    rw [offP_ptOf h κ ha hb hc hd]; rfl
  rw [SFComponents.boxMean, hsum, SFComponents.card_Iq, qG, smul_smul]
  congr 1
  simp only [hL]
  push_cast
  field_simp

lemma norm_mean_sq_le (h : ℕ) (b : Pts h → E) :
    ‖(((2 * h + 1 : ℕ) : ℝ) ^ 4)⁻¹ • ∑ x : Pts h, b x‖ ^ 2 ≤ ∑ x : Pts h, ‖b x‖ ^ 2 := by
  set L := 2 * h + 1 with hL
  have hL1 : (1 : ℝ) ≤ L := by simp only [hL]; push_cast; linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  have hc : (Finset.univ : Finset (Pts h)).card = L ^ 4 := by simp [hL]
  have h1 := Cochain.norm_sum_sq_le_card (Finset.univ : Finset (Pts h)) b
  rw [hc] at h1
  rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity)]
  have hS : 0 ≤ ∑ x : Pts h, ‖b x‖ ^ 2 := by positivity
  calc ((L : ℝ) ^ 4)⁻¹ ^ 2 * ‖∑ x : Pts h, b x‖ ^ 2 ≤ ((L : ℝ) ^ 4)⁻¹ ^ 2 * (((L ^ 4 : ℕ) : ℝ) *
        ∑ x : Pts h, ‖b x‖ ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((L : ℝ) ^ 4)⁻¹ * ∑ x : Pts h, ‖b x‖ ^ 2 := by push_cast; field_simp
    _ ≤ ∑ x : Pts h, ‖b x‖ ^ 2 := by
        have : ((L : ℝ) ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
        nlinarith

/-- `‖𝔮B‖² ≤ 3(‖𝔩B‖² + Σ_x‖B̄(c₋, x)‖² + Σ_x‖B̄(c₊, x)‖²)`. -/
lemma qG_le {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (κ : Fin 4) (B : Fin 4 → Site n → E) :
    ‖qG B y h κ‖ ^ 2 ≤ 3 * (‖ellG B y h κ‖ ^ 2 + ∑ x : Pts h, ‖Bbar B y h x‖ ^ 2 +
      ∑ x : Pts h, ‖Bbar B (y + (2 * h + 1) • unit n κ) h x‖ ^ 2) := by
  set c := (((2 * h + 1 : ℕ) : ℝ) ^ 4)⁻¹ with hc
  have e : qG B y h κ = ellG B y h κ - c • ∑ x : Pts h, Bbar B y h x +
      c • ∑ x : Pts h, Bbar B (y + (2 * h + 1) • unit n κ) h x := by
    simp only [qG, ellG, ← hc, Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_sub, smul_add]; abel
  have h1 := norm_mean_sq_le h (fun x => Bbar B y h x)
  have h2 := norm_mean_sq_le h (fun x => Bbar B (y + (2 * h + 1) • unit n κ) h x)
  rw [e]
  have := Cochain.norm_sub3_sq (ellG B y h κ) (c • ∑ x : Pts h, Bbar B y h x)
    (-(c • ∑ x : Pts h, Bbar B (y + (2 * h + 1) • unit n κ) h x))
  rw [sub_neg_eq_add, norm_neg] at this
  simp only [hc] at this h1 h2 ⊢
  linarith

/-- **`lem:unit-form-trivial`(ii), the pair of blocks with an explicit constant**: on the box
`B¹(c₋) ∪ B¹(c₊)` of a bond `c = (c₋, κ)`, the sum of `‖B‖²` over its bonds (inside `B¹(c₋)`, inside `B¹(c₊)`, and
the `L³` bonds crossing from one to the other) is at most `2¹⁷L¹⁶` times
`Σ_{p ⊂ B¹(c)}‖(∂B)(p)‖² + Σ_x‖B̄(c₋, x)‖² + Σ_x‖B̄(c₊, x)‖² + ‖(𝔩B)(c)‖²`, the plaquettes of the box being those
inside `B¹(c₋)`, inside `B¹(c₊)`, and crossing. -/
theorem pair_bound {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (κ : Fin 4) (B : Fin 4 → Site n → E)
    (hn : 4 * h + 2 ≤ n) :
    Bsum (boxF y h κ B) (cub (2 * h + 1)) + Bsum (shG (2 * h + 1) (boxF y h κ B)) (cub (2 * h + 1)) +
        ∑ b ∈ Finset.range (2 * h + 1), ∑ c ∈ Finset.range (2 * h + 1), ∑ d ∈ Finset.range (2 * h + 1),
          ‖boxF y h κ B 0 (2 * h + 1 - 1) b c d‖ ^ 2 ≤
      2 ^ 17 * ((2 * h + 1 : ℕ) : ℝ) ^ 16 *
        (Ptot (boxF y h κ B) (cub (2 * h + 1)) + Ptot (shG (2 * h + 1) (boxF y h κ B)) (cub (2 * h + 1)) +
          XP (2 * h + 1) (boxF y h κ B) + ∑ x : Pts h, ‖Bbar B y h x‖ ^ 2 +
          ∑ x : Pts h, ‖Bbar B (y + (2 * h + 1) • unit n κ) h x‖ ^ 2 + ‖ellG B y h κ‖ ^ 2) := by
  set L := 2 * h + 1 with hL
  set F := boxF y h κ B with hF
  set yP := y + L • unit n κ with hyP
  set Xm := Bsum F (cub L)
  set Xp := Bsum (shG L F) (cub L)
  set Pm := Ptot F (cub L)
  set Pp := Ptot (shG L F) (cub L)
  set XPv := XP L F
  set Sm := ∑ x : Pts h, ‖Bbar B y h x‖ ^ 2
  set Sp := ∑ x : Pts h, ‖Bbar B yP h x‖ ^ 2
  set El := ‖ellG B y h κ‖ ^ 2
  have hL1 : (1 : ℝ) ≤ L := by simp only [hL]; push_cast; linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  have hPm : 0 ≤ Pm := by
    have := plaq_nonneg F (cub L); simp only [Pm]; unfold Ptot
    linarith [this 0 1, this 0 2, this 0 3, this 1 2, this 1 3, this 2 3]
  have hPp : 0 ≤ Pp := by
    have := plaq_nonneg (shG L F) (cub L); simp only [Pp]; unfold Ptot
    linarith [this 0 1, this 0 2, this 0 3, this 1 2, this 1 3, this 2 3]
  have hXP : 0 ≤ XPv := by simp only [XPv]; unfold XP; positivity
  have hSm : 0 ≤ Sm := by positivity
  have hSp : 0 ≤ Sp := by positivity
  have hEl : 0 ≤ El := by positivity
  -- the two blocks
  have hm := blk_bound y h κ B hn
  have hp : Xp ≤ 1536 * (L : ℝ) ^ 11 * (Pp + Sp) := by
    have := blk_bound yP h κ B hn
    have e : shG L F = boxF yP h κ B := shG_boxF y h κ B
    show Bsum (shG L F) (cub L) ≤ 1536 * (L : ℝ) ^ 11 * (Ptot (shG L F) (cub L) + Sp)
    rw [e]; exact this
  -- the crossing bonds
  have hc := pair_cross L (by omega) F
  have hbm : (L : ℝ) ^ 2 * ‖SFComponents.boxMean L (fun a b c d => F 0 a b c d)‖ ^ 2 = ‖qG B y h κ‖ ^ 2 := by
    rw [boxMean_eq, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), ← mul_assoc, inv_pow,
      mul_inv_cancel₀ (by positivity), one_mul]
  rw [hbm] at hc
  have hq := qG_le y h κ B
  have hC1 : (1536 : ℝ) * L ^ 11 ≥ 0 := by positivity
  have hL5 : (L : ℝ) ^ 5 ≤ L ^ 16 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL11 : (L : ℝ) ^ 11 ≤ L ^ 16 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL516 : (L : ℝ) ^ 5 * L ^ 11 = L ^ 16 := by ring
  -- assemble
  have hcross : ∑ b ∈ Finset.range L, ∑ c ∈ Finset.range L, ∑ d ∈ Finset.range L, ‖F 0 (L - 1) b c d‖ ^ 2 ≤
      64 * (L : ℝ) ^ 5 * (XPv + (1536 * (L : ℝ) ^ 11 * (Pm + Sm) + 1536 * (L : ℝ) ^ 11 * (Pp + Sp)) +
        3 * (El + Sm + Sp)) := by
    refine hc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have := add_le_add hm hp
    linarith
  have hfin : Xm + Xp + 64 * (L : ℝ) ^ 5 * (XPv + (1536 * (L : ℝ) ^ 11 * (Pm + Sm) +
      1536 * (L : ℝ) ^ 11 * (Pp + Sp)) + 3 * (El + Sm + Sp)) ≤
      2 ^ 17 * (L : ℝ) ^ 16 * (Pm + Pp + XPv + Sm + Sp + El) := by
    have e1 : 64 * (L : ℝ) ^ 5 * (1536 * (L : ℝ) ^ 11) = 98304 * L ^ 16 := by ring
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ L ^ 16 - L ^ 11 by linarith) (add_nonneg hPm hSm),
      mul_nonneg (show (0 : ℝ) ≤ L ^ 16 - L ^ 11 by linarith) (add_nonneg hPp hSp),
      mul_nonneg (show (0 : ℝ) ≤ L ^ 16 - L ^ 5 by linarith) hXP,
      mul_nonneg (show (0 : ℝ) ≤ L ^ 16 - L ^ 5 by linarith) (add_nonneg hEl (add_nonneg hSm hSp)),
      mul_nonneg (pow_nonneg (show (0 : ℝ) ≤ L by linarith) 16) (add_nonneg hPm hSm)]
  have := add_le_add_left hcross (Xm + Xp)
  linarith

end Pairs

/-! ### (U5) `lem:unit-form-trivial`(iii): the conclusion -/

section Conclusion

open Lattices SeqDom SequenceAverages MultiscaleAverages LatticePaths BlockPaths RetainedGauge
open scoped Matrix.Norms.L2Operator

/-- **A point of `T^{(n)}` in `𝒪 = Ω_{n+1}` has its parent in `𝒪`**: `𝒪` is a union of the cells of `T^{(n+1)}`,
and the cell containing a point is unique. -/
lemma parent_mem_O (S : SeqDom) {n : ℕ} (hn : n < S.k) (z : Site (nn (hS S) S.mT S.k n))
    (hz : levelPoint S n z ∈ S.Ω (n + 1)) :
    levelPoint S (n + 1) (RetainedInteriorParentChain.parent S n z) ∈ S.Ω (n + 1) := by
  have hn1 : n + 1 ≤ S.k := Nat.succ_le_of_lt hn
  rw [S.Ω_eq_cells hn1] at hz
  obtain ⟨y', ⟨hyT, hyΩ⟩, hzy⟩ := Set.mem_iUnion₂.1 hz
  have hT := SFBounds.T_zero_of_mem S (levelPoint_mem_lattice S hn.le z)
  obtain ⟨q, _, hU⟩ := S.unique_cell hn1 hT
  have h1 := hU y' ⟨hyT, hzy⟩
  have h2 := hU _ ⟨levelPoint_mem_lattice S hn1 _, RetainedInteriorParentChain.parent_cell S hn z⟩
  rw [← h2.trans h1.symm] at hyΩ
  exact hyΩ

/-- **The parent of `z + e_κ`** is the parent `w` of `z` or `w + e_κ`. -/
lemma parent_add_unit (S : SeqDom) {n : ℕ} (hn : n < S.k) (z : Site (nn (hS S) S.mT S.k n)) (κ : Fin 4) :
    RetainedInteriorParentChain.parent S n (z + unit _ κ) = RetainedInteriorParentChain.parent S n z ∨
      RetainedInteriorParentChain.parent S n (z + unit _ κ) =
        RetainedInteriorParentChain.parent S n z + unit _ κ := by
  set w := RetainedInteriorParentChain.parent S n z with hw
  set d := offP (hS S) (RetainedGauge.parentCoordinate S n z) with hd
  have hz : z = ofs (up (hS S) S.mT S.k n w) d := RetainedGauge.parentCoordinate_eq_ofs S hn z
  have hdM : AxialReference.InM (hS S) d := offP_inM _ _
  by_cases hκ : d κ < hS S
  · left
    have hd' : AxialReference.InM (hS S) (d + Pi.single κ 1) := fun σ => by
      by_cases hσ : σ = κ
      · subst hσ; simp; have := hdM σ; omega
      · simp [Pi.single_apply, hσ]; exact hdM σ
    rw [hz, ← one_smul ℤ (unit _ κ), ← ofs_add_single]
    exact RetainedGauge.parent_of_child S hn w _ hd'
  · right
    have hκ' : d κ = hS S := by have := hdM κ; omega
    set d' := d - Pi.single κ (2 * (hS S : ℤ)) with hd'def
    have hd' : AxialReference.InM (hS S) d' := fun σ => by
      by_cases hσ : σ = κ
      · subst hσ; simp [hd'def, hκ']; omega
      · simp [hd'def, Pi.single_apply, hσ]; exact hdM σ
    have e : z + unit _ κ = ofs (up (hS S) S.mT S.k n (w + unit _ κ)) d' := by
      rw [hz, RetainedUnit.up_add_unit S hn w κ]
      have : d = d' + Pi.single κ (2 * (hS S : ℤ)) := by simp [hd'def]
      rw [this, ofs_add_single]
      unfold ofs
      funext σ
      by_cases hσ : σ = κ
      · subst hσ; simp [unit]; push_cast; ring
      · simp [unit, Pi.single_apply, hσ]
    rw [e]
    exact RetainedGauge.parent_of_child S hn _ _ hd'

/-- **A bond of `𝖻(𝒪)` starts in the block of the first end of a bond of `𝖼(𝒪)` of its direction.** -/
lemma bO_parent_cO (S : SeqDom) {n : ℕ} (hn : n < S.k) {κ : Fin 4} {z : Site (nn (hS S) S.mT S.k n)}
    (hb : (κ, z) ∈ bO S n) : (κ, RetainedInteriorParentChain.parent S n z) ∈ cO S n := by
  rcases hb with hb | hb
  · exact Or.inl (parent_mem_O S hn z hb)
  · have h := parent_mem_O S hn _ hb
    rcases parent_add_unit S hn z κ with e | e
    · exact Or.inl (e ▸ h)
    · exact Or.inr (e ▸ h)

open Classical in
/-- **The bonds of `𝖻(𝒪)` by the blocks**: `Σ_{b ∈ 𝖻(𝒪)} f(b) ≤ Σ_{c ∈ 𝖼(𝒪)} Σ_{x ∈ B¹(c₋)} f(κ_c, x)` for `f ≥ 0`. -/
lemma sum_bO_le (S : SeqDom) {n : ℕ} (hn : n < S.k) (f : Fin 4 × Site (nn (hS S) S.mT S.k n) → ℝ)
    (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ Finset.univ.filter (· ∈ bO S n), f b ≤
      ∑ c ∈ Finset.univ.filter (· ∈ cO S n), ∑ x : Pts (hS S), f (c.1, ofs (up (hS S) S.mT S.k n c.2) (offP (hS S) x)) := by
  have hbij := blockDec_bijective (hS S) S.mT S.k n hn
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun κ _ => ?_
  rw [← hbij.sum_comp (fun z => if (κ, z) ∈ bO S n then f (κ, z) else 0), Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun w _ => ?_
  split_ifs with hc
  · exact Finset.sum_le_sum fun x _ => by split_ifs <;> [exact le_rfl; exact hf _]
  · refine le_of_eq (Finset.sum_eq_zero fun x _ => ?_)
    rw [if_neg]
    intro hb
    apply hc
    have := bO_parent_cO S hn hb
    rwa [RetainedGauge.parent_of_child S hn w _ (offP_inM _ _)] at this

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The direction-`κ` bonds from the block `B¹(c₋)`: inside the block or crossing to `B¹(c₊)`. -/
lemma sum_dir_le_box {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (κ : Fin 4) (B : Fin 4 → Site n → E) :
    ∑ x : Pts h, ‖B κ (ofs y (offP h x))‖ ^ 2 ≤
      Cochain.Bsum (boxF y h κ B) (Cochain.cub (2 * h + 1)) +
        ∑ b ∈ Finset.range (2 * h + 1), ∑ c ∈ Finset.range (2 * h + 1), ∑ d ∈ Finset.range (2 * h + 1),
          ‖boxF y h κ B 0 (2 * h + 1 - 1) b c d‖ ^ 2 := by
  set L := 2 * h + 1 with hL
  set F := boxF y h κ B with hF
  have e1 : ∑ x : Pts h, ‖B κ (ofs y (offP h x))‖ ^ 2 = ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L,
      ∑ c ∈ Finset.range L, ∑ d ∈ Finset.range L, ‖F 0 a b c d‖ ^ 2 := by
    rw [sum_pts_cube h κ (fun x => ‖B κ (ofs y (offP h x))‖ ^ 2)]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc =>
      Finset.sum_congr rfl fun d hd => ?_
    simp only [Finset.mem_range] at ha hb hc hd
    rw [offP_ptOf h κ ha hb hc hd]; rfl
  have e2 : ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L, ∑ c ∈ Finset.range L, ∑ d ∈ Finset.range L,
      ‖F 0 a b c d‖ ^ 2 = ∑ a ∈ Finset.range (L - 1), ∑ b ∈ Finset.range L, ∑ c ∈ Finset.range L,
        ∑ d ∈ Finset.range L, ‖F 0 a b c d‖ ^ 2 + ∑ b ∈ Finset.range L, ∑ c ∈ Finset.range L,
          ∑ d ∈ Finset.range L, ‖F 0 (L - 1) b c d‖ ^ 2 := by
    have e : ∀ g : ℕ → ℝ, ∑ a ∈ Finset.range L, g a = ∑ a ∈ Finset.range (L - 1), g a + g (L - 1) :=
      fun g => by rw [← Finset.sum_range_succ, Nat.sub_add_cancel (by omega)]
    exact e (fun a => ∑ b ∈ Finset.range L, ∑ c ∈ Finset.range L, ∑ d ∈ Finset.range L, ‖F 0 a b c d‖ ^ 2)
  have hB : ∑ a ∈ Finset.range (L - 1), ∑ b ∈ Finset.range L, ∑ c ∈ Finset.range L, ∑ d ∈ Finset.range L,
      ‖F 0 a b c d‖ ^ 2 ≤ Cochain.Bsum F (Cochain.cub L) := by
    unfold Cochain.Bsum; simp only [Cochain.cub]
    have := fun (i : Fin 4) => (0 : ℝ)
    have n1 : 0 ≤ ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range (L - 1), ∑ c ∈ Finset.range L, ∑ d ∈ Finset.range L,
        ‖F 1 a b c d‖ ^ 2 := by positivity
    have n2 : 0 ≤ ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L, ∑ c ∈ Finset.range (L - 1), ∑ d ∈ Finset.range L,
        ‖F 2 a b c d‖ ^ 2 := by positivity
    have n3 : 0 ≤ ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L, ∑ c ∈ Finset.range L, ∑ d ∈ Finset.range (L - 1),
        ‖F 3 a b c d‖ ^ 2 := by positivity
    linarith
  rw [e1, e2]
  linarith

/-- The energy of the plaquettes with the base point `z`, all ordered planes. -/
def gpl {n : ℕ} [NeZero n] (B : Fin 4 → Site n → E) (z : Site n) : ℝ := ∑ μ : Fin 4, ∑ ν : Fin 4, ‖circG B μ ν z‖ ^ 2

/-- The energy of the plaquettes with the base point in the block of `y'`. -/
def Gblk {n : ℕ} [NeZero n] (B : Fin 4 → Site n → E) (y' : Site n) (h : ℕ) : ℝ :=
  ∑ x : Pts h, gpl B (ofs y' (offP h x))

lemma gpl_nonneg {n : ℕ} [NeZero n] (B : Fin 4 → Site n → E) (z : Site n) : 0 ≤ gpl B z := by
  unfold gpl; positivity

lemma circ_le_gpl {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (κ : Fin 4) (B : Fin 4 → Site n → E) (i j : Fin 4)
    (a b c d : ℕ) : ‖Cochain.circ (boxF y h κ B) i j a b c d‖ ^ 2 ≤ gpl B (bpt y h κ a b c d) := by
  rw [circ_boxF]
  unfold gpl
  have h1 : ‖circG B (Coarse.sig κ i) (Coarse.sig κ j) (bpt y h κ a b c d)‖ ^ 2 ≤
      ∑ ν : Fin 4, ‖circG B (Coarse.sig κ i) ν (bpt y h κ a b c d)‖ ^ 2 :=
    Finset.single_le_sum (f := fun ν => ‖circG B (Coarse.sig κ i) ν (bpt y h κ a b c d)‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ _)
  have h2 : ∑ ν : Fin 4, ‖circG B (Coarse.sig κ i) ν (bpt y h κ a b c d)‖ ^ 2 ≤
      ∑ μ : Fin 4, ∑ ν : Fin 4, ‖circG B μ ν (bpt y h κ a b c d)‖ ^ 2 :=
    Finset.single_le_sum (f := fun μ => ∑ ν : Fin 4, ‖circG B μ ν (bpt y h κ a b c d)‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ _)
  linarith

lemma Gblk_eq {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (κ : Fin 4) (B : Fin 4 → Site n → E) :
    Gblk B y h = ∑ a ∈ Finset.range (2 * h + 1), ∑ b ∈ Finset.range (2 * h + 1),
      ∑ c ∈ Finset.range (2 * h + 1), ∑ d ∈ Finset.range (2 * h + 1), gpl B (bpt y h κ a b c d) := by
  rw [Gblk, sum_pts_cube h κ (fun x => gpl B (ofs y (offP h x)))]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc =>
    Finset.sum_congr rfl fun d hd => ?_
  simp only [Finset.mem_range] at ha hb hc hd
  rw [offP_ptOf h κ ha hb hc hd]; rfl

lemma plaq_le_Gblk {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (κ : Fin 4) (B : Fin 4 → Site n → E) (μ ν : Fin 4) :
    Cochain.plaq (boxF y h κ B) (Cochain.cub (2 * h + 1)) μ ν ≤ Gblk B y h := by
  rw [Gblk_eq y h κ B]
  unfold Cochain.plaq
  simp only [Cochain.cub]
  refine (Coarse.sum4_mono (fun _ _ _ _ => by positivity) (Nat.sub_le _ _) (Nat.sub_le _ _) (Nat.sub_le _ _)
    (Nat.sub_le _ _)).trans ?_
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
    Finset.sum_le_sum fun d _ => circ_le_gpl y h κ B μ ν a b c d

lemma Ptot_le_Gblk {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (κ : Fin 4) (B : Fin 4 → Site n → E) :
    Cochain.Ptot (boxF y h κ B) (Cochain.cub (2 * h + 1)) ≤ 6 * Gblk B y h := by
  unfold Cochain.Ptot
  have := plaq_le_Gblk y h κ B
  linarith [this 0 1, this 0 2, this 0 3, this 1 2, this 1 3, this 2 3]

lemma XP_le_Gblk {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (κ : Fin 4) (B : Fin 4 → Site n → E) :
    Cochain.XP (2 * h + 1) (boxF y h κ B) ≤ 3 * Gblk B y h := by
  set L := 2 * h + 1 with hL
  rw [Gblk_eq y h κ B]
  unfold Cochain.XP
  have hs : ∀ b c d : ℕ, ‖Cochain.circ (boxF y h κ B) 0 1 (L - 1) b c d‖ ^ 2 +
      ‖Cochain.circ (boxF y h κ B) 0 2 (L - 1) b c d‖ ^ 2 + ‖Cochain.circ (boxF y h κ B) 0 3 (L - 1) b c d‖ ^ 2 ≤
      3 * gpl B (bpt y h κ (L - 1) b c d) := fun b c d => by
    have := circ_le_gpl y h κ B; linarith [this 0 1 (L - 1) b c d, this 0 2 (L - 1) b c d, this 0 3 (L - 1) b c d]
  calc _ ≤ ∑ b ∈ Finset.range L, ∑ c ∈ Finset.range L, ∑ d ∈ Finset.range L, 3 * gpl B (bpt y h κ (L - 1) b c d) :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => hs b c d
    _ = 3 * ∑ b ∈ Finset.range L, ∑ c ∈ Finset.range L, ∑ d ∈ Finset.range L, gpl B (bpt y h κ (L - 1) b c d) := by
        simp only [Finset.mul_sum]
    _ ≤ 3 * ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L, ∑ c ∈ Finset.range L, ∑ d ∈ Finset.range L,
          gpl B (bpt y h κ a b c d) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact Finset.single_le_sum (f := fun a => ∑ b ∈ Finset.range L, ∑ c ∈ Finset.range L,
          ∑ d ∈ Finset.range L, gpl B (bpt y h κ a b c d))
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            gpl_nonneg _ _) (Finset.mem_range.2 (by omega))

/-- **In a block outside `𝒪` the means vanish**, for `B` vanishing off `𝖻(𝒪)`: the paths of `𝐆(y, x)` run in the
block, whose bonds have no end in `𝒪`. -/
lemma Bbar_zero_off_O (S : SeqDom) {n : ℕ} (hn : n < S.k) (B : Fin 4 → Site (nn (hS S) S.mT S.k n) → E)
    (hB0 : ∀ σ z, (σ, z) ∉ bO S n → B σ z = 0) {w : Site (nn (hS S) S.mT S.k (n + 1))}
    (hw : levelPoint S (n + 1) w ∉ S.Ω (n + 1)) (x : Pts (hS S)) :
    Bbar B (up (hS S) S.mT S.k n w) (hS S) x = 0 := by
  have hpar : ∀ v : Fin 4 → ℤ, AxialReference.InM (hS S) v →
      levelPoint S n (ofs (up (hS S) S.mT S.k n w) v) ∉ S.Ω (n + 1) := fun v hv hz => by
    have := parent_mem_O S hn _ hz
    rw [RetainedGauge.parent_of_child S hn w v hv] at this
    exact hw this
  have hz : ∀ i, psum (stair (up (hS S) S.mT S.k n w) (offP (hS S) x)
      (ordG (hS S) x (RelativeAverage.enumG (hS S) x i)) 0) B = 0 := fun i => by
    unfold psum
    refine List.sum_eq_zero fun e he => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
    obtain ⟨v, v', hv, hv', hs, hp⟩ := stair_bond _ (hS S) x _ ht
    obtain ⟨z, σ, s⟩ := t
    simp only [Bond.plus] at hs hp
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp
      simp only [bval, Bool.false_eq_true, ↓reduceIte]
      rw [hB0, neg_zero]
      rintro (h1 | h1)
      · rw [hp] at h1; exact hpar v' hv' h1
      · rw [show z - unit _ σ + unit _ σ = z by abel, hs] at h1; exact hpar v hv h1
    · simp only [↓reduceIte] at hp
      simp only [bval, ↓reduceIte]
      rw [hB0]
      rintro (h1 | h1)
      · rw [hs] at h1; exact hpar v hv h1
      · rw [hp] at h1; exact hpar v' hv' h1
  simp only [Bbar, hz, Finset.sum_const_zero, smul_zero]

/-- `Σ_x‖B̄(y', x)‖²`. -/
def SBb {n : ℕ} [NeZero n] (B : Fin 4 → Site n → E) (y' : Site n) (h : ℕ) : ℝ := ∑ x : Pts h, ‖Bbar B y' h x‖ ^ 2

open Classical in
/-- The blocks at the ends of the bonds of `𝖼(𝒪)`. -/
def Wends (S : SeqDom) (n : ℕ) : Finset (Site (nn (hS S) S.mT S.k (n + 1))) :=
  Finset.univ.filter fun w => ∃ κ : Fin 4, (κ, w) ∈ cO S n ∨ (κ, w - unit _ κ) ∈ cO S n

open Classical in
lemma count_minus (S : SeqDom) (n : ℕ) (f : Site (nn (hS S) S.mT S.k (n + 1)) → ℝ) (hf : ∀ w, 0 ≤ f w) :
    ∑ c ∈ Finset.univ.filter (· ∈ cO S n), f c.2 ≤ 4 * ∑ w ∈ Wends S n, f w := by
  calc ∑ c ∈ Finset.univ.filter (· ∈ cO S n), f c.2
      ≤ ∑ c ∈ (Finset.univ : Finset (Fin 4)) ×ˢ Wends S n, f c.2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) fun _ _ _ => hf _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        simp only [Finset.mem_product, Finset.mem_univ, true_and, Wends, Finset.mem_filter]
        exact ⟨c.1, Or.inl hc⟩
    _ = 4 * ∑ w ∈ Wends S n, f w := by rw [Finset.sum_product]; simp

open Classical in
lemma count_plus (S : SeqDom) (n : ℕ) (f : Site (nn (hS S) S.mT S.k (n + 1)) → ℝ) (hf : ∀ w, 0 ≤ f w) :
    ∑ c ∈ Finset.univ.filter (· ∈ cO S n), f (c.2 + unit _ c.1) ≤ 4 * ∑ w ∈ Wends S n, f w := by
  calc ∑ c ∈ Finset.univ.filter (· ∈ cO S n), f (c.2 + unit _ c.1)
      ≤ ∑ c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)),
          if c.2 + unit _ c.1 ∈ Wends S n then f (c.2 + unit _ c.1) else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun c _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; apply h2
          simp only [Wends, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨c.1, Or.inr (by rwa [add_sub_cancel_right])⟩
        · exact hf _
        · exact le_rfl
    _ = ∑ κ : Fin 4, ∑ w ∈ Wends S n, f w := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun κ _ => ?_
        rw [← Finset.sum_filter]
        exact Finset.sum_nbij' (· + unit _ κ) (· - unit _ κ)
          (fun w hw => by simpa using hw) (fun w hw => by simp [Wends] at hw ⊢; simpa using hw)
          (fun w _ => by simp) (fun w _ => by simp) (fun w _ => rfl)
    _ = 4 * ∑ w ∈ Wends S n, f w := by simp

open Classical in
/-- **`lem:unit-form-trivial`(iii), the conclusion for `E`-valued forms**: for `B` vanishing off `𝖻(𝒪)` with
`(𝔩B)(c) = 0` for `c ∈ 𝖼(𝒪)`,
`Σ_{b ∈ 𝖻(𝒪)}‖B(b)‖² ≤ 2¹⁷L¹⁶(60Σ_{w}Σ_{z ∈ B¹(w)}Σ_{μ,ν}‖(∂B)(p_{μν}(z))‖² + 8Σ_wΣ_x‖B̄(w, x)‖²)`, the sums over the
blocks at the ends of the bonds of `𝖼(𝒪)`. -/
theorem conclusion_generic (S : SeqDom) {n : ℕ} (hn : n < S.k) (hn4 : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n)
    (B : Fin 4 → Site (nn (hS S) S.mT S.k n) → E)
    (hell : ∀ c ∈ cO S n, ellG B (up (hS S) S.mT S.k n c.2) (hS S) c.1 = 0) :
    ∑ b ∈ Finset.univ.filter (· ∈ bO S n), ‖B b.1 b.2‖ ^ 2 ≤
      2 ^ 17 * ((2 * hS S + 1 : ℕ) : ℝ) ^ 16 *
        (60 * ∑ w ∈ Wends S n, Gblk B (up (hS S) S.mT S.k n w) (hS S) +
          8 * ∑ w ∈ Wends S n, SBb B (up (hS S) S.mT S.k n w) (hS S)) := by
  set K := 2 ^ 17 * ((2 * hS S + 1 : ℕ) : ℝ) ^ 16 with hK
  have hK0 : 0 ≤ K := by positivity
  have hup : ∀ (w : Site (nn (hS S) S.mT S.k (n + 1))) (κ : Fin 4),
      up (hS S) S.mT S.k n (w + unit _ κ) = up (hS S) S.mT S.k n w + (2 * hS S + 1) • unit _ κ := fun w κ => by
    rw [LevelsBridge.up_add (hS S) S.mT S.k n hn, up_unit]
  -- each bond of `𝖼(𝒪)`
  have hc : ∀ c ∈ Finset.univ.filter (· ∈ cO S n), ∑ x : Pts (hS S), ‖B c.1 (ofs (up (hS S) S.mT S.k n c.2) (offP (hS S) x))‖ ^ 2 ≤
      K * (9 * Gblk B (up (hS S) S.mT S.k n c.2) (hS S) + 6 * Gblk B (up (hS S) S.mT S.k n (c.2 + unit _ c.1)) (hS S) +
        SBb B (up (hS S) S.mT S.k n c.2) (hS S) + SBb B (up (hS S) S.mT S.k n (c.2 + unit _ c.1)) (hS S)) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    set y := up (hS S) S.mT S.k n c.2
    have h1 := sum_dir_le_box y (hS S) c.1 B
    have h2 := pair_bound y (hS S) c.1 B hn4
    rw [hell c hc, norm_zero] at h2
    have h3 := Ptot_le_Gblk y (hS S) c.1 B
    have h4 : Cochain.Ptot (Cochain.shG (2 * hS S + 1) (boxF y (hS S) c.1 B)) (Cochain.cub (2 * hS S + 1)) ≤
        6 * Gblk B (up (hS S) S.mT S.k n (c.2 + unit _ c.1)) (hS S) := by
      rw [shG_boxF, hup]; exact Ptot_le_Gblk _ (hS S) c.1 B
    have h5 := XP_le_Gblk y (hS S) c.1 B
    have hyP : y + (2 * hS S + 1) • unit _ c.1 = up (hS S) S.mT S.k n (c.2 + unit _ c.1) := (hup c.2 c.1).symm
    rw [hyP, ← hK] at h2
    have hBs : 0 ≤ Cochain.Bsum (Cochain.shG (2 * hS S + 1) (boxF y (hS S) c.1 B)) (Cochain.cub (2 * hS S + 1)) := by
      unfold Cochain.Bsum; positivity
    have hstep : ∑ x : Pts (hS S), ‖B c.1 (ofs y (offP (hS S) x))‖ ^ 2 ≤
        K * (Cochain.Ptot (boxF y (hS S) c.1 B) (Cochain.cub (2 * hS S + 1)) +
          Cochain.Ptot (Cochain.shG (2 * hS S + 1) (boxF y (hS S) c.1 B)) (Cochain.cub (2 * hS S + 1)) +
          Cochain.XP (2 * hS S + 1) (boxF y (hS S) c.1 B) + ∑ x : Pts (hS S), ‖Bbar B y (hS S) x‖ ^ 2 +
          ∑ x : Pts (hS S), ‖Bbar B (up (hS S) S.mT S.k n (c.2 + unit _ c.1)) (hS S) x‖ ^ 2 + 0 ^ 2) := by
      linarith
    refine hstep.trans (mul_le_mul_of_nonneg_left ?_ hK0)
    simp only [SBb]
    have hG0 : 0 ≤ Gblk B (up (hS S) S.mT S.k n (c.2 + unit _ c.1)) (hS S) :=
      Finset.sum_nonneg fun _ _ => gpl_nonneg _ _
    linarith
  -- sum over the bonds of `𝖼(𝒪)`
  have hsum := sum_bO_le S hn (fun b => ‖B b.1 b.2‖ ^ 2) (fun _ => by positivity)
  have hG : ∀ w, 0 ≤ Gblk B (up (hS S) S.mT S.k n w) (hS S) := fun w => Finset.sum_nonneg fun _ _ => gpl_nonneg _ _
  have hS0 : ∀ w, 0 ≤ SBb B (up (hS S) S.mT S.k n w) (hS S) := fun w => by unfold SBb; positivity
  have c1 := count_minus S n (fun w => Gblk B (up (hS S) S.mT S.k n w) (hS S)) hG
  have c2 := count_plus S n (fun w => Gblk B (up (hS S) S.mT S.k n w) (hS S)) hG
  have c3 := count_minus S n (fun w => SBb B (up (hS S) S.mT S.k n w) (hS S)) hS0
  have c4 := count_plus S n (fun w => SBb B (up (hS S) S.mT S.k n w) (hS S)) hS0
  refine hsum.trans ((Finset.sum_le_sum hc).trans ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hK0
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  try simp only at c1 c2 c3 c4
  linarith

end Conclusion

/-! ### (U5) Geometry, the conversions, and `lem:unit-form-trivial`(iii) -/

section Final

open Lattices SeqDom SequenceAverages MultiscaleAverages LatticePaths BlockPaths RetainedGauge
open scoped Matrix.Norms.L2Operator Matrix

lemma dist_unit_le (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (z : Site (nn (hS S) S.mT S.k n)) (ν : Fin 4) :
    dist (levelPoint S n (z + unit _ ν)) (levelPoint S n z) ≤ sp S.L S.k n := by
  rw [RetainedInteriorStraddling.levelPoint_step S hn, dist_comm]
  have hEq : levelPoint S n z + SequenceIndex.step S n ν = S.bend n (levelPoint S n z) ν := by
    unfold SequenceIndex.step SeqDom.bend
    congr 1
    funext μ
    simp [Pi.single_apply]
  rw [hEq]
  exact S.dist_bend n _ ν

/-- **The blocks at the ends of the bonds of `𝖼(𝒪)` are near `𝒪`**: a point within two steps of such a block lies
within `3a_{n+1}` of `𝒪`. -/
lemma near_O (S : SeqDom) {n : ℕ} (hn : n < S.k) {w : Site (nn (hS S) S.mT S.k (n + 1))} (hw : w ∈ Wends S n)
    (x : Pts (hS S)) (μ ν : Fin 4) (e₁ e₂ : ℕ) (he₁ : e₁ ≤ 1) (he₂ : e₂ ≤ 1) :
    ∃ Y₀ ∈ S.Ω (n + 1), dist (levelPoint S n (ofs (up (hS S) S.mT S.k n w) (offP (hS S) x) + e₁ • unit _ μ +
      e₂ • unit _ ν)) Y₀ ≤ 3 * sp S.L S.k (n + 1) := by
  set z := ofs (up (hS S) S.mT S.k n w) (offP (hS S) x) with hz
  have hsn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hsucc : sp S.L S.k (n + 1) = S.L * sp S.L S.k n := Lattices.SeqDom.sp_succ S.L S.k n
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  -- the point and its block
  have h1 : dist (levelPoint S n z) (levelPoint S (n + 1) w) ≤ sp S.L S.k (n + 1) / 2 :=
    RetainedUnit.dist_le_of_mem_Δ (child_mem_parent_cell S hn w _ (offP_inM _ _))
  have hstep : ∀ (z' : Site (nn (hS S) S.mT S.k n)) (κ : Fin 4) (e : ℕ), e ≤ 1 →
      dist (levelPoint S n (z' + e • unit _ κ)) (levelPoint S n z') ≤ sp S.L S.k n := fun z' κ e he => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 he with rfl | rfl
    · simp [hsn.le]
    · simpa using dist_unit_le S hn.le z' κ
  have h2 := hstep (z + e₁ • unit _ μ) ν e₂ he₂
  have h3 := hstep z μ e₁ he₁
  -- the block and `𝒪`
  obtain ⟨Y₀, hY₀, hwY⟩ : ∃ Y₀ ∈ S.Ω (n + 1), dist (levelPoint S (n + 1) w) Y₀ ≤ sp S.L S.k (n + 1) := by
    simp only [Wends, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨κ, hκ | hκ⟩ := hw
    · rcases hκ with h | h
      · exact ⟨_, h, by simp [Lattices.sp_pos S.Lpos (n + 1) |>.le]⟩
      · exact ⟨_, h, RetainedUnit.dist_ends_le S hn w κ⟩
    · rcases hκ with h | h
      · refine ⟨_, h, ?_⟩
        have := RetainedUnit.dist_ends_le S hn (w - unit _ κ) κ
        rwa [sub_add_cancel, dist_comm] at this
      · exact ⟨_, by rwa [sub_add_cancel] at h, by simp [Lattices.sp_pos S.Lpos (n + 1) |>.le]⟩
  refine ⟨Y₀, hY₀, ?_⟩
  have t1 := dist_triangle (levelPoint S n (z + e₁ • unit _ μ + e₂ • unit _ ν)) (levelPoint S n (z + e₁ • unit _ μ))
    (levelPoint S n z)
  have t2 := dist_triangle (levelPoint S n z) (levelPoint S (n + 1) w) Y₀
  have t3 := dist_triangle (levelPoint S n (z + e₁ • unit _ μ + e₂ • unit _ ν)) (levelPoint S n z) Y₀
  have hle : 2 * sp S.L S.k n ≤ sp S.L S.k (n + 1) := by rw [hsucc]; nlinarith
  linarith

/-- A point within `3a_{n+1}` of `𝒪`. -/
def NearO (S : SeqDom) (n : ℕ) (u : Site (nn (hS S) S.mT S.k n)) : Prop :=
  ∃ Y₀ ∈ S.Ω (n + 1), dist (levelPoint S n u) Y₀ ≤ 3 * sp S.L S.k (n + 1)

/-- **A bond with both ends near `𝒪` is a bond of the layer `n` of the old sequence in `Ω_D`**, if `Ω_D` contains the
`3a_{n+1}`-neighbourhood of `𝒪` and `RM ≥ 4L`. -/
lemma retBond_of_near (S : SeqDom) {n : ℕ} (hn : n < S.k) (hRM4 : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (ΩD : Set (Tor (ellT S.L S.mT)))
    (hΩD : ∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * sp S.L S.k (n + 1)) → z ∈ ΩD)
    {κ : Fin 4} {z : Site (nn (hS S) S.mT S.k n)} (h1 : NearO S n z) (h2 : NearO S n (z + unit _ κ)) :
    RetBond S n ΩD κ z := by
  have hn1 : n + 1 ≤ S.k := Nat.succ_le_of_lt hn
  obtain ⟨Y, hY, hzY⟩ := h1
  have hzΩ : levelPoint S n z ∈ S.Ω n := by
    have := S.layer_bonds_i_four hRM4 hn1 hY hzY; simpa using this
  refine ⟨⟨hn.le, levelPoint_mem_lattice S hn.le z, Or.inl ?_, ?_, ?_⟩, ?_, ?_⟩
  · show levelPoint S n z ∈ (oldSeq S n).Ω n
    rw [oldSeq_Ω_le S le_rfl]; exact hzΩ
  · show levelPoint S n z ∉ (oldSeq S n).Ω (n + 1)
    rw [oldSeq_Ω_gt S (Nat.lt_succ_self n)]; exact Set.notMem_empty _
  · show levelPoint S n z + SequenceIndex.step S n κ ∉ (oldSeq S n).Ω (n + 1)
    rw [oldSeq_Ω_gt S (Nat.lt_succ_self n)]; exact Set.notMem_empty _
  · exact hΩD _ ⟨Y, hY, hzY⟩
  · show S.bend n (levelPoint S n z) κ ∈ ΩD
    have hEq : S.bend n (levelPoint S n z) κ = levelPoint S n (z + unit _ κ) := by
      rw [RetainedInteriorStraddling.levelPoint_step S hn.le]
      unfold SequenceIndex.step SeqDom.bend
      congr 1
      funext μ
      simp [Pi.single_apply]
    rw [hEq]; exact hΩD _ h2

open Classical in
/-- **The plaquettes over the blocks at the ends of the bonds of `𝖼(𝒪)`.** -/
def Pends (S : SeqDom) (n : ℕ) : Finset (Fin 4 × Fin 4 × Site (nn (hS S) S.mT S.k n)) :=
  Finset.univ.filter fun p => p.1 < p.2.1 ∧ RetainedInteriorParentChain.parent S n p.2.2 ∈ Wends S n

/-- The plaquettes of `Pends` have their bonds in the layer `n` of the old sequence in `Ω_D`. -/
lemma retPlaq_Pends (S : SeqDom) {n : ℕ} (hn : n < S.k) (hRM4 : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (ΩD : Set (Tor (ellT S.L S.mT)))
    (hΩD : ∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * sp S.L S.k (n + 1)) → z ∈ ΩD)
    (p : Fin 4 × Fin 4 × Site (nn (hS S) S.mT S.k n)) (hp : p ∈ Pends S n) :
    p.1 < p.2.1 ∧ RetPlaq S n ΩD p.1 p.2.1 p.2.2 := by
  simp only [Pends, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨μ, ν, z⟩ := p
  obtain ⟨hμν, hw⟩ := hp
  refine ⟨hμν, ?_⟩
  set w := RetainedInteriorParentChain.parent S n z
  have hz : z = ofs (up (hS S) S.mT S.k n w) (offP (hS S) (RetainedGauge.parentCoordinate S n z)) :=
    RetainedGauge.parentCoordinate_eq_ofs S hn z
  have hnear : ∀ e₁ e₂ : ℕ, e₁ ≤ 1 → e₂ ≤ 1 → NearO S n (z + e₁ • unit _ μ + e₂ • unit _ ν) := fun e₁ e₂ h₁ h₂ => by
    have := near_O S hn hw (RetainedGauge.parentCoordinate S n z) μ ν e₁ e₂ h₁ h₂
    rw [← hz] at this; exact this
  have n00 : NearO S n z := by simpa using hnear 0 0 (by norm_num) (by norm_num)
  have n10 : NearO S n (z + unit _ μ) := by simpa using hnear 1 0 (by norm_num) (by norm_num)
  have n01 : NearO S n (z + unit _ ν) := by simpa using hnear 0 1 (by norm_num) (by norm_num)
  have n11 : NearO S n (z + unit _ μ + unit _ ν) := by simpa using hnear 1 1 (by norm_num) (by norm_num)
  have n11' : NearO S n (z + unit _ ν + unit _ μ) := by rw [add_right_comm]; exact n11
  exact ⟨retBond_of_near S hn hRM4 ΩD hΩD n00 n10, retBond_of_near S hn hRM4 ΩD hΩD n10 n11,
    retBond_of_near S hn hRM4 ΩD hΩD n01 n11', retBond_of_near S hn hRM4 ΩD hΩD n00 n01⟩

section EllFlat
open RelativeAverage AverageHolo
variable {N : ℕ}
/-- **`L·Q̃(id) = 𝔩`**: the linear part of `(1/i)log(M(e^{iB})(c)M(id)(c)⁻¹)` at `B = 0` is
`siteL(c₋) - siteL(c₊) + TsumL`. -/
theorem Qt_oneC {n : ℕ} [NeZero n] (y : Site n) (μ : Fin 4) (h : ℕ) :
    ((2 * h + 1 : ℕ) : ℂ) • Qt (oneC (N := N)) y μ h = siteL y h - siteL (cPlus y μ h) h + TsumL y μ h := by
  have hL : (((2 * h + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hM := hasFDerivAt_avgM_one (N := N) y μ h
  have h1 : ((avgM (moveC (oneC (N := N)) 0) y μ h : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    rw [moveC_zero, avgM_oneC]; rfl
  have hl := (RelativeAverage.LogM_comp_one (X := fun B => ((avgM (moveC (oneC (N := N)) B) y μ h :
    (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) (p₀ := 0) hM h1).fun_const_smul (1 / Complex.I : ℂ)
  have e : (fun B => (1 / Complex.I : ℂ) • LogM ((avgM (moveC (oneC (N := N)) B) y μ h *
      (avgM (oneC (N := N)) y μ h)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) =
      fun B => (1 / Complex.I : ℂ) • LogM ((avgM (moveC (oneC (N := N)) B) y μ h :
        (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) := by
    funext B; rw [avgM_oneC, _root_.inv_one, mul_one]
  simp only [Qt, Qpl, smul_smul, mul_inv_cancel₀ hL, one_smul, e]
  rw [hl.fderiv, smul_smul, show (1 / Complex.I * Complex.I : ℂ) = 1 by field_simp, one_smul]

/-- The path sums commute with `flat`. -/
lemma psum_flat {n : ℕ} [NeZero n] (B : Form1 N n) : ∀ γ : List (Bond n),
    psum γ (fun σ z => flat (B σ z)) = flat (BsumL γ B)
  | [] => by simp [psum, BsumL]
  | b :: γ => by
    have ih := psum_flat B γ
    simp only [psum] at ih ⊢
    rw [List.map_cons, List.sum_cons, ih, BsumL_cons, ContinuousLinearMap.add_apply, map_add]
    congr 1
    obtain ⟨z, σ, s⟩ := b
    cases s <;> simp [bval, bondL, evalL]

lemma cPlus_eq {n : ℕ} [NeZero n] (y : Site n) (κ : Fin 4) (h : ℕ) : cPlus y κ h = y + (2 * h + 1) • unit n κ := by
  rw [cPlus, show (Pi.single κ ((2 * h + 1 : ℕ) : ℤ) : Fin 4 → ℤ) = 0 + Pi.single κ ((2 * h + 1 : ℕ) : ℤ) by simp,
    ofs_add_single, ofs_zero, natCast_zsmul]

lemma real_smul_flat (r : ℝ) (X : Matrix (Fin N) (Fin N) ℂ) : r • flat X = flat ((r : ℂ) • X) := by
  rw [map_smul]; rfl

/-- **`𝔩 = LQ̃(id)` on matrix-valued forms**: `ellG(flat ∘ B)(c) = flat(L(Q̃B)(c))` at `V = id`. -/
theorem ellG_flat {n : ℕ} [NeZero n] (B : Form1 N n) (y : Site n) (h : ℕ) (κ : Fin 4) :
    ellG (fun σ z => flat (B σ z)) y h κ = flat (((2 * h + 1 : ℕ) : ℂ) • Qt (oneC (N := N)) y κ h B) := by
  rw [← ContinuousLinearMap.smul_apply, Qt_oneC, cPlus_eq]
  simp only [ellG, Bbar, segG, psum_flat, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, siteL,
    TsumL_eq_segS, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply, segS]
  simp only [real_smul_flat, ← map_sum, ← map_sub, ← map_add, ← map_smul]
  congr 1
  simp only [smul_add, smul_sub, Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  push_cast
  simp only [bsG]
  abel

end EllFlat

open Classical in
/-- **`embB B` is supported in the bonds of the layer `n` in `Ω_D`.** -/
lemma embB_supp (S : SeqDom) {n : ℕ} (hn : n < S.k) (ΩD : Set (Tor (ellT S.L S.mT)))
    (hΩD : ∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * sp S.L S.k (n + 1)) → z ∈ ΩD) {N : ℕ}
    (B : Form1 N (nn (hS S) S.mT S.k n)) (c : SequenceIndex.LBond (oldSeq S n))
    (hc : c ∉ BlockFormDirichlet.retainedLayerBonds (oldSeq S n) ΩD) : embB S n B c = 0 := by
  unfold embB
  rw [dif_neg]
  rintro ⟨b, hb, he⟩
  apply hc
  have hsn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hsucc : sp S.L S.k (n + 1) = S.L * sp S.L S.k n := Lattices.SeqDom.sp_succ S.L S.k n
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hle : sp S.L S.k n ≤ 3 * sp S.L S.k (n + 1) := by rw [hsucc]; nlinarith
  have hd := dist_unit_le S hn.le b.2 b.1
  have hnear1 : NearO S n b.2 := by
    rcases hb with h | h
    · exact ⟨_, h, by rw [dist_self]; exact mul_nonneg (by norm_num) (Lattices.sp_pos S.Lpos _).le⟩
    · exact ⟨_, h, by rw [dist_comm]; linarith⟩
  have hnear2 : NearO S n (b.2 + unit _ b.1) := by
    rcases hb with h | h
    · exact ⟨_, h, by linarith⟩
    · exact ⟨_, h, by rw [dist_self]; exact mul_nonneg (by norm_num) (Lattices.sp_pos S.Lpos _).le⟩
  obtain ⟨Y1, hY1, h1⟩ := hnear1
  obtain ⟨Y2, hY2, h2⟩ := hnear2
  obtain ⟨⟨j, y, μ⟩, hq⟩ := c
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  refine ⟨hΩD _ ⟨Y1, hY1, h1⟩, ?_⟩
  show S.bend n (levelPoint S n b.2) b.1 ∈ ΩD
  have hEq : S.bend n (levelPoint S n b.2) b.1 = levelPoint S n (b.2 + unit _ b.1) := by
    rw [RetainedInteriorStraddling.levelPoint_step S hn.le]
    unfold SequenceIndex.step SeqDom.bend
    congr 1
    funext ν
    simp [Pi.single_apply]
  rw [hEq]; exact hΩD _ ⟨Y2, hY2, h2⟩

/-! ### Matrix-valued forms -/

section Conv

variable {N : ℕ}

lemma norm_flat_sq (X : Matrix (Fin N) (Fin N) ℂ) : ‖flat X‖ ^ 2 = N * hs2 X := by
  rw [norm_flat, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hs_sq]

lemma circG_flat {n : ℕ} [NeZero n] (B : Form1 N n) (μ ν : Fin 4) (z : Site n) :
    circG (fun σ z => flat (B σ z)) μ ν z = flat (circ B μ ν z) := by
  simp only [circG, circ, map_add, map_sub]

lemma hs2_neg (X : Matrix (Fin N) (Fin N) ℂ) : hs2 (-X) = hs2 X := by
  simp [hs2]

/-- `Σ_{μ,ν}|(∂B)(p_{μν}(z))|² = 2Σ_{μ<ν}|(∂B)(p_{μν}(z))|²`. -/
lemma sum_planes_all {n : ℕ} [NeZero n] (B : Form1 N n) (z : Site n) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, hs2 (circ B μ ν z) =
      2 * ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then hs2 (circ B μ ν z) else 0 := by
  have hanti : ∀ μ ν, circ B ν μ z = -circ B μ ν z := fun μ ν => by simp only [circ]; abel
  have hdiag : ∀ μ, circ B μ μ z = 0 := fun μ => by simp only [circ]; abel
  have e : ∀ μ ν : Fin 4, hs2 (circ B μ ν z) = (if μ < ν then hs2 (circ B μ ν z) else 0) +
      (if ν < μ then hs2 (circ B ν μ z) else 0) := fun μ ν => by
    rcases lt_trichotomy μ ν with h | h | h
    · rw [if_pos h, if_neg (not_lt.2 h.le), add_zero]
    · subst h; simp [hdiag, hs2, ntr]
    · rw [if_neg (not_lt.2 h.le), if_pos h, zero_add, hanti ν μ, hs2_neg]
  rw [Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => e μ ν]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun μ ν => if ν < μ then hs2 (circ B ν μ z) else 0)]
  ring

end Conv

section Totals

variable {N : ℕ}

open Classical in
lemma sum_Wends_blocks (S : SeqDom) {n : ℕ} (hn : n < S.k) (f : Site (nn (hS S) S.mT S.k n) → ℝ) :
    ∑ w ∈ Wends S n, ∑ x : Pts (hS S), f (ofs (up (hS S) S.mT S.k n w) (offP (hS S) x)) =
      ∑ z, if RetainedInteriorParentChain.parent S n z ∈ Wends S n then f z else 0 := by
  have hbij := blockDec_bijective (hS S) S.mT S.k n hn
  rw [← hbij.sum_comp (fun z => if RetainedInteriorParentChain.parent S n z ∈ Wends S n then f z else 0),
    Fintype.sum_prod_type]
  simp only [RetainedGauge.parent_of_child S hn _ _ (offP_inM _ _)]
  symm
  calc ∑ w, ∑ x : Pts (hS S), (if w ∈ Wends S n then f (ofs (up (hS S) S.mT S.k n w) (offP (hS S) x)) else 0)
      = ∑ w, (if w ∈ Wends S n then ∑ x : Pts (hS S), f (ofs (up (hS S) S.mT S.k n w) (offP (hS S) x)) else 0) :=
        Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
    _ = _ := by rw [Finset.sum_ite_mem, Finset.univ_inter]

open Classical in
/-- `Σ_{w}Gblk(flat ∘ B)(w) = 2NΣ_{p ∈ Pends}|(∂B)(p)|²`. -/
lemma Gblk_total (S : SeqDom) {n : ℕ} (hn : n < S.k) (B : Form1 N (nn (hS S) S.mT S.k n)) :
    ∑ w ∈ Wends S n, Gblk (fun σ z => flat (B σ z)) (up (hS S) S.mT S.k n w) (hS S) =
      2 * N * ∑ p ∈ Pends S n, hs2 (circ B p.1 p.2.1 p.2.2) := by
  have e1 : ∀ w, Gblk (fun σ z => flat (B σ z)) (up (hS S) S.mT S.k n w) (hS S) =
      ∑ x : Pts (hS S), (N : ℝ) * (2 * ∑ μ : Fin 4, ∑ ν : Fin 4,
        if μ < ν then hs2 (circ B μ ν (ofs (up (hS S) S.mT S.k n w) (offP (hS S) x))) else 0) := fun w => by
    simp only [Gblk, gpl, circG_flat, norm_flat_sq, ← Finset.mul_sum, sum_planes_all]
  simp only [e1]
  rw [sum_Wends_blocks S hn (fun z => (N : ℝ) * (2 * ∑ μ : Fin 4, ∑ ν : Fin 4,
    if μ < ν then hs2 (circ B μ ν z) else 0))]
  rw [Pends, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have hswap : ∀ F : Fin 4 → Fin 4 → Site (nn (hS S) S.mT S.k n) → ℝ,
      ∑ μ, ∑ ν, ∑ z, F μ ν z = ∑ z, ∑ μ, ∑ ν, F μ ν z := fun F => by
    calc ∑ μ, ∑ ν, ∑ z, F μ ν z = ∑ μ, ∑ z, ∑ ν, F μ ν z := Finset.sum_congr rfl fun μ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [Finset.mul_sum, Finset.sum_congr rfl fun μ _ => Finset.mul_sum _ _ _]
  simp only [Finset.mul_sum]
  rw [hswap]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs with hz
  · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    by_cases hμν : μ < ν <;> simp [hμν, hz]; ring
  · symm
    refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
    simp [hz]

lemma Bbar_flat {n : ℕ} [NeZero n] (B : Form1 N n) (y : Site n) (h : ℕ) (x : Pts h) :
    Bbar (fun σ z => flat (B σ z)) y h x =
      flat (((((RelativeAverage.nG h x : ℂ))⁻¹ • ∑ i, RelativeAverage.bsG (N := N) y h x i) B)) := by
  simp only [Bbar, psum_flat, real_smul_flat, ← map_sum, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_sum', Finset.sum_apply, RelativeAverage.bsG]
  push_cast; rfl

lemma stair_offP_zero {n : ℕ} [NeZero n] (y : Site n) : ∀ (l : List (Fin 4)) (o : Fin 4 → ℤ),
    stair y (0 : Fin 4 → ℤ) l o = []
  | [], _ => rfl
  | μ :: l, o => by simp [stair, segZ, seg, stair_offP_zero y l]

/-- **The bound on the means**: `Σ_{w}Σ_x‖B̄(flat ∘ B)(w, x)‖² ≤ N re𝐆^{(2)}(B)`, the sum over the blocks at the ends of
`𝖼(𝒪)`, for `B` with values in `𝔤` vanishing off `𝖻(𝒪)`, when `Ω_{n+2} = ∅`. -/
lemma SBb_total [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {n : ℕ} (hn : n < S.k)
    (hΩ2 : S.Ω (n + 2) = ∅) (B : Form1 N (nn (hS S) S.mT S.k n)) (hB : ∀ μ x, B μ x ∈ G.lie)
    (hB0 : ∀ σ z, (σ, z) ∉ bO S n → B σ z = 0) :
    ∑ w ∈ Wends S n, SBb (fun σ z => flat (B σ z)) (up (hS S) S.mT S.k n w) (hS S) ≤
      N * (G2 S n RelativeAverage.oneC B).re := by
  classical
  set Bt : Site (nn (hS S) S.mT S.k (n + 1)) → Pts (hS S) → Matrix (Fin N) (Fin N) ℂ := fun w x =>
    ((((RelativeAverage.nG (hS S) x : ℂ))⁻¹ •
      ∑ i, RelativeAverage.bsG (N := N) (up (hS S) S.mT S.k n w) (hS S) x i) B) with hBt
  have hSB : ∀ w, SBb (fun σ z => flat (B σ z)) (up (hS S) S.mT S.k n w) (hS S) = N * ∑ x, hs2 (Bt w x) := by
    intro w; simp only [SBb, Bbar_flat, norm_flat_sq, ← Finset.mul_sum]; rfl
  have hBtH : ∀ w x, (Bt w x)ᴴ = Bt w x := fun w x => by
    have hmem : Bt w x ∈ G.lie := by
      simp only [hBt, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply]
      rw [show (((RelativeAverage.nG (hS S) x : ℂ))⁻¹) = ((((RelativeAverage.nG (hS S) x : ℝ))⁻¹ : ℝ) : ℂ) by
        push_cast; rfl]
      exact G.smul_mem_lie (sum_mem_lie hG _ fun i _ => BsumL_mem_lie hG _ hB) _
    exact hmem.1
  have hoff : ∀ w, levelPoint S (n + 1) w ∉ S.Ω (n + 1) → ∀ x, Bt w x = 0 := fun w hw x => by
    have := Bbar_zero_off_O S hn (fun σ z => flat (B σ z)) (fun σ z hz => by rw [hB0 σ z hz, map_zero]) hw x
    rw [Bbar_flat] at this
    exact flat.injective (this.trans (map_zero _).symm)
  have hctr : ∀ w x, offP (hS S) x = 0 → Bt w x = 0 := fun w x hx => by
    simp only [hBt, RelativeAverage.bsG, hx, stair_offP_zero, RelativeAverage.BsumL, List.map_nil, List.sum_nil,
      Finset.sum_const_zero, smul_zero, ContinuousLinearMap.zero_apply]
  -- `re𝐆^{(2)}` as the sum over the points of `𝒪`
  have hG2 : (G2 S n RelativeAverage.oneC B).re =
      ∑ w ∈ Finset.univ.filter (fun w => levelPoint S (n + 1) w ∈ S.Ω (n + 1)), ∑ x, hs2 (Bt w x) := by
    rw [G2_oneC, Complex.re_sum]
    have hΓ : ∀ w, levelPoint S (n + 1) w ∈ S.Γ (n + 1) ↔ levelPoint S (n + 1) w ∈ S.Ω (n + 1) := fun w => by
      simp only [SeqDom.Γ, Set.mem_diff, Set.mem_inter_iff, hΩ2, Set.mem_empty_iff_false, not_false_eq_true,
        and_true]
      exact ⟨fun h => h.1, fun h => ⟨h, levelPoint_mem_lattice S (Nat.succ_le_of_lt hn) w⟩⟩
    simp only [hΓ]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Complex.re_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Pts (hS S) => offP (hS S) x ≠ 0)]
    have h0 : ∑ x ∈ Finset.univ.filter (fun x : Pts (hS S) => ¬ offP (hS S) x ≠ 0), hs2 (Bt w x) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        simp only [Finset.mem_filter, not_not] at hx
        rw [hctr w x hx.2]; simp [hs2, ntr]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    change (ntr (Bt w x * Bt w x)).re = hs2 (Bt w x)
    rw [hs2, hBtH]
  rw [hG2, Finset.mul_sum]
  simp only [hSB]
  calc ∑ w ∈ Wends S n, (N : ℝ) * ∑ x, hs2 (Bt w x)
      ≤ ∑ w, (N : ℝ) * ∑ x, hs2 (Bt w x) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => hs2_nonneg _)
    _ = ∑ w ∈ Finset.univ.filter (fun w => levelPoint S (n + 1) w ∈ S.Ω (n + 1)), (N : ℝ) * ∑ x, hs2 (Bt w x) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w => levelPoint S (n + 1) w ∈ S.Ω (n + 1))]
        have h0 : ∑ w ∈ Finset.univ.filter (fun w => ¬ levelPoint S (n + 1) w ∈ S.Ω (n + 1)),
            (N : ℝ) * ∑ x, hs2 (Bt w x) = 0 := Finset.sum_eq_zero fun w hw => by
          simp only [Finset.mem_filter] at hw
          simp [hoff w hw.2, hs2, ntr]
        rw [h0, add_zero]

end Totals

open Classical in
/-- **`lem:unit-form-trivial`(iii)**: at the trivial pair `(id, 0)` of the old sequence, with `V^{(n)} = id`, for
every function `B` on `𝖻(𝒪)` with values in `𝔤`, extended by zero, with `Q̃B = 0`,
`re⟨B, Δ^{(n)}B⟩ ≥ Σ_p|(∂B)(p)|² + re𝐆^{(2)}(B) ≥ γ_fΣ_{b ∈ 𝖻(𝒪)}|B(b)|²`, `γ_f = (120·2¹⁷L¹⁶)⁻¹`, the first sum over the
plaquettes of `T^{(n)}` over the blocks at the ends of the bonds of `𝖼(𝒪)` (which contain all plaquettes of the boxes
`B¹(c)`); under the conditions of `thm:landau-operators` on the old sequence, `RM ≥ 4L`, `Ω_{n+2} = ∅`
(`def:step-setting`), and `Ω_D ⊇` the `3a_{n+1}`-neighbourhood of `𝒪`. -/
theorem unit_form_trivial_iii [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L M₁ R₁ : ℕ}
    {ϱb ā₀ cPair c₄ cRS cDiv : ℝ}
    (hT : WalkLocal.RetainedLandauOperatorsLargeTorusTheorem hG L M₁ R₁ ϱb ā₀ cPair c₄ cRS cDiv)
    (S : SeqDom) (n : ℕ) (hn : n < S.k) (hL : S.L = L) (hM : M₁ ≤ S.L ^ S.mM) (hR : R₁ ≤ S.R)
    (hϱ : ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (hRM4 : 4 * S.L ≤ S.R * S.L ^ S.mM) (hΩ2 : S.Ω (n + 2) = ∅)
    (ΩD : Set (Tor (ellT S.L S.mT))) (hW : (oldSeq S n).IsWide ΩD)
    (hD : ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), WalkBridge.GridDirichlet (oldSeq S n) hM hR ΩD)
    (hΩD : ∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * sp S.L S.k (n + 1)) → z ∈ ΩD)
    {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hσ : σ.Vref = RelativeAverage.oneC)
    (B : Form1 N (nn (hS S) S.mT S.k n)) (hB : ∀ μ x, B μ x ∈ G.lie)
    (hB0 : ∀ ν z, (ν, z) ∉ bO S n → B ν z = 0) (hQ : ∀ c ∈ cO S n, σ.Qt B c = 0) :
    ∑ p ∈ Pends S n, hs2 (circ B p.1 p.2.1 p.2.2) + (G2 S n RelativeAverage.oneC B).re ≤
        (unitForm hG S n ΩD RelativeAverage.oneC 0 σ B).re ∧
      ((120 : ℝ) * 2 ^ 17 * ((2 * hS S + 1 : ℕ) : ℝ) ^ 16)⁻¹ *
          ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2) ≤
        ∑ p ∈ Pends S n, hs2 (circ B p.1 p.2.1 p.2.2) + (G2 S n RelativeAverage.oneC B).re := by
  refine ⟨unitForm_trivial_circ hG hT S n hn hL hM hR hϱ h10 ΩD hW hD σ hσ B hB (fun b hb => hB0 b.1 b.2 hb)
    (embB_supp S hn ΩD hΩD B) (Pends S n) (retPlaq_Pends S hn hRM4 ΩD hΩD), ?_⟩
  -- the conclusion, through the forms with values in `ℂ^{N×N}`
  have hn4 : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by
    have := RetainedUnit.four_h_le_nn S hn; omega
  have hell : ∀ c ∈ cO S n, ellG (fun ν z => flat (B ν z)) (up (hS S) S.mT S.k n c.2) (hS S) c.1 = 0 := by
    intro c hc
    rw [ellG_flat]
    have h := hQ c hc
    simp only [CoordSetting.Qt, hσ] at h
    rw [h, smul_zero, map_zero]
  have hgen := conclusion_generic S hn hn4 (fun ν z => flat (B ν z)) hell
  have hG1 := Gblk_total S hn B
  have hS1 := SBb_total hG S hn hΩ2 B hB hB0
  have hl : ∑ b ∈ Finset.univ.filter (· ∈ bO S n), ‖flat (B b.1 b.2)‖ ^ 2 =
      N * ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2) := by
    simp only [norm_flat_sq, Finset.mul_sum]
  rw [hl, hG1] at hgen
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hSB0 : 0 ≤ ∑ w ∈ Wends S n, SBb (fun ν z => flat (B ν z)) (up (hS S) S.mT S.k n w) (hS S) :=
    Finset.sum_nonneg fun _ _ => by unfold SBb; positivity
  have hP0 : 0 ≤ ∑ p ∈ Pends S n, hs2 (circ B p.1 p.2.1 p.2.2) := Finset.sum_nonneg fun _ _ => hs2_nonneg _
  have hG20 : 0 ≤ (G2 S n RelativeAverage.oneC B).re := by
    have := hS1.trans' hSB0; exact nonneg_of_mul_nonneg_right (by linarith) hN
  set K := (2 : ℝ) ^ 17 * ((2 * hS S + 1 : ℕ) : ℝ) ^ 16 with hK
  have hK0 : 0 < K := by positivity
  have hmain : (N : ℝ) * ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2) ≤
      (N : ℝ) * (120 * K * (∑ p ∈ Pends S n, hs2 (circ B p.1 p.2.1 p.2.2) + (G2 S n RelativeAverage.oneC B).re)) := by
    refine hgen.trans ?_
    have := mul_le_mul_of_nonneg_left hS1 (show (0 : ℝ) ≤ 8 * K by positivity)
    nlinarith
  have hmain' := le_of_mul_le_mul_left hmain hN
  rw [show ((120 : ℝ) * 2 ^ 17 * ((2 * hS S + 1 : ℕ) : ℝ) ^ 16) = 120 * K by rw [hK]; ring]
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith

/-- `C B̃` vanishes off `𝖻'`: its values are those of `B̃` on `𝖻'^*` and of `h` on the central bonds. -/
lemma Cmap_zero_off {N : ℕ} {h m k j : ℕ} {G : GaugeGroup N} {rM : ℝ} (σ : CoordSetting G (r0 h rM) h m k j)
    (B : Form1 N (nn h m k j)) {ν : Fin 4} {z : Site (nn h m k j)} (hb : (ν, z) ∉ σ.bset) :
    σ.Cmap B ν z = 0 := by
  classical
  have hs : (ν, z) ∉ σ.bStar := fun h' => hb h'.1
  have hc : (ν, z) ∉ σ.central := by
    rintro ⟨c, hc, he⟩
    exact hb (he ▸ σ.central_mem c hc)
  simp only [CoordSetting.Cmap, Pi.sub_apply, CoordSetting.restrictStar, if_neg hs,
    hmap_apply_not_central σ _ hc, sub_zero]

open Classical in
/-- **`lem:unit-form-trivial`(iii), the last statement**: `re⟨CB̃, Δ^{(n)}CB̃⟩ ≥ γ_fΣ_{b ∈ 𝖻^*(𝒪)}|B̃(b)|²` for the
functions `B̃` on `𝖻^*(𝒪)` with values in `𝔤`, in the coordinate setting of the step (`𝖼' = 𝖼(𝒪)`, `𝖻' = 𝖻(𝒪)`, real,
`V^{(n)} = id`). -/
theorem unit_form_trivial_iii_C [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    {L M₁ R₁ : ℕ} {ϱb ā₀ cPair c₄ cRS cDiv : ℝ}
    (hT : WalkLocal.RetainedLandauOperatorsLargeTorusTheorem hG L M₁ R₁ ϱb ā₀ cPair c₄ cRS cDiv)
    (S : SeqDom) (n : ℕ) (hn : n < S.k) (hL : S.L = L) (hM : M₁ ≤ S.L ^ S.mM) (hR : R₁ ≤ S.R)
    (hϱ : ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (hRM4 : 4 * S.L ≤ S.R * S.L ^ S.mM) (hΩ2 : S.Ω (n + 2) = ∅)
    (ΩD : Set (Tor (ellT S.L S.mT))) (hW : (oldSeq S n).IsWide ΩD)
    (hD : ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), WalkBridge.GridDirichlet (oldSeq S n) hM hR ΩD)
    (hΩD : ∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * sp S.L S.k (n + 1)) → z ∈ ΩD)
    {rM r : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hσ : σ.Vref = RelativeAverage.oneC)
    (hcs : ∀ c, c ∈ σ.cset ↔ c ∈ cO S n) (hbs : ∀ b, b ∈ σ.bset ↔ b ∈ bO S n)
    (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT) (hreal : σ.IsReal)
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr (hS S)))
    (Bt : Form1 N (nn (hS S) S.mT S.k n)) (hBt : ∀ μ x, Bt μ x ∈ G.lie) :
    ((120 : ℝ) * 2 ^ 17 * ((2 * hS S + 1 : ℕ) : ℝ) ^ 16)⁻¹ *
        ∑ b ∈ Finset.univ.filter (· ∈ σ.bStar), hs2 (Bt b.1 b.2) ≤
      (unitForm hG S n ΩD RelativeAverage.oneC 0 σ (σ.Cmap Bt)).re := by
  set CB := σ.Cmap Bt with hCB
  have hCg : ∀ μ x, CB μ x ∈ G.lie := Cmap_mem_lie σ hh hm hn hG hGc hreal hLog hrM hrMG hBt
  have hC0 : ∀ ν z, (ν, z) ∉ bO S n → CB ν z = 0 := fun ν z hz =>
    Cmap_zero_off σ Bt (fun h' => hz ((hbs _).1 h'))
  have hCQ : ∀ c ∈ cO S n, σ.Qt CB c = 0 := fun c hc => by
    have := LQt_Cmap σ hh hm hn hrM Bt ((hcs c).2 hc)
    rcases smul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (Nat.cast_ne_zero.2 (by omega))
    · exact h0
  obtain ⟨h1, h2⟩ := unit_form_trivial_iii hG hT S n hn hL hM hR hϱ h10 hRM4 hΩ2 ΩD hW hD hΩD σ hσ CB hCg hC0 hCQ
  refine le_trans ?_ (h2.trans h1)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ b ∈ Finset.univ.filter (· ∈ σ.bStar), hs2 (Bt b.1 b.2)
      = ∑ b ∈ Finset.univ.filter (· ∈ σ.bStar), hs2 (CB b.1 b.2) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have := congrFun (congrFun (restrictStar_Cmap σ Bt) b.1) b.2
        simp only [CoordSetting.restrictStar, if_pos hb] at this
        rw [← hCB] at this; rw [this]
    _ ≤ ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (CB b.1 b.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          exact (hbs b).1 hb.1) fun _ _ _ => hs2_nonneg _

end Final

end RetainedUnit
end CoreLean

end
