module

public import CoreLean.RetainedLandauGaugeRemainder
public import CoreLean.RetainedGlobalBounds
public import CoreLean.RetainedLandauOperatorsGauge
public import CoreLean.RetainedLandauOperatorsReal
public import CoreLean.RetainedFluctuationPropagatorGaugeBound

@[expose] public section

/-! The scalar operators in the Landau correction, with Dirichlet support. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  PairConcrete SFBounds SmallFieldBlocks WalkBridge WalkLocal CompressedInverse
open BlockFormDirichlet Blocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Scalars[" S "]" => Form0 N (SequenceAverages.N0 S)
local notation "Coarse[" S "]" => BPt S → Mat
local notation "logUnit" => fun W : Matˣ => LogM (W : Mat)
local notation "weightOne" => (fun _ => (1 : ℝ))
local notation "blockSpacing[" S "," p "]" => (a0 S * aB S p)

/-- The physical scalar operator G′R in the correction. -/
def correctionGreen (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S]) : Module.End ℂ (Scalars[S]) :=
  let D := S.ef ⁻¹' ΩD
  Gp S hG (fun _ => True) logUnit U₀ 1 D ∘ₗ RsD S hG (fun _ => True) logUnit U₀ 1 D

/-- The lift G′²Q′*(Q′G′²Q′*)⁻¹, with the inverse compressed on the supported block data. -/
def correctionLift (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S]) : Coarse[S] →ₗ[ℂ] Scalars[S] :=
  let D := S.ef ⁻¹' ΩD
  let F := Gp S hG (fun _ => True) logUnit U₀ 1 D
  F ∘ₗ F ∘ₗ QpseqStar S (fun _ => True) logUnit U₀ ∘ₗ
    blockInvD S hG (fun _ => True) logUnit U₀ 1 D

/-- The coarse identities and the two diamond-norm estimates of the scalar correction operators. -/
def GaugeStepOperatorProperties (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S]) (B_R C_H : ℝ) : Prop :=
  let D := S.ef ⁻¹' ΩD
  let Q := Qpseq S (fun _ => True) logUnit U₀
  let F := correctionGreen S hG ΩD U₀
  let H := correctionLift S hG ΩD U₀
  (∀ ν, Q (H ν) = piB S hG D ν) ∧
  (∀ f, Q (F f) = 0) ∧
  (∀ (f : Scalars[S]) (M : ℝ), 0 ≤ M → (∀ x, f x ∈ G.lieC) →
    (∀ x, vectorBlockSpacing S x ^ 2 * ‖f x‖ ≤ M) →
    GaugeCorrectionBound S U₀ (F f) (B_R * M)) ∧
  (∀ (ν : Coarse[S]) (M : ℝ), 0 ≤ M → (∀ y, ‖ν y‖ ≤ M) →
    GaugeCorrectionBound S U₀ (H ν) (C_H * M))

/-- The lift is a right inverse after the prescribed compression of the data. -/
theorem correctionLift_coarse (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S])
    (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U₀ y x ∈ G.complexified)
    (hKD : UnitMD S hG (⟨fun _ => True, logUnit, U₀, 0, 1, S.ef ⁻¹' ΩD⟩ : Data S N))
    (ν : Coarse[S]) :
    Qpseq S (fun _ => True) logUnit U₀ (correctionLift S hG ΩD U₀ ν) =
      piB S hG (S.ef ⁻¹' ΩD) ν := by
  let D := S.ef ⁻¹' ΩD
  let F := Gp S hG (fun _ => True) logUnit U₀ 1 D
  let Q := Qpseq S (fun _ => True) logUnit U₀
  let Qs := QpseqStar S (fun _ => True) logUnit U₀
  let H := correctionLift S hG ΩD U₀
  have hSupp : piF0 hG D (H ν) = H ν :=
    (Gp_supp S hG U₀ 1 D (fun _ => True) logUnit _).1
  have hSupported := scalar_average_retained S hG U₀ D
    (fun x hx => (hWide.hwide x hx).1) hW (H ν) hSupp
  exact hSupported.symm.trans (P_T_cinv (T := Mop F Q Qs) (piB_idem S hG D) hKD ν)

/-- The gauge correction Green term has zero determining-set average. -/
theorem correctionGreen_coarse_zero (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S])
    (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U₀ y x ∈ G.complexified)
    (hKD : UnitMD S hG (⟨fun _ => True, logUnit, U₀, 0, 1, S.ef ⁻¹' ΩD⟩ : Data S N))
    (f : Scalars[S]) :
    Qpseq S (fun _ => True) logUnit U₀ (correctionGreen S hG ΩD U₀ f) = 0 :=
  retained_landau_Qpseq_Gp_RsD_zero hG ΩD U₀ hWide hW hKD f

private lemma correctionSpacing_eq (S : SeqDom) (p : Bp S) {x : Fine[S]}
    (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1) :
    vectorBlockSpacing S x = blockSpacing[S,p] := by
  unfold vectorBlockSpacing aB
  rw [← bc_of_mem_blk S.toDomSeq p.2 hx, sc_bc]

private lemma correctionWeightedValue_iff (S : SeqDom) {ι : Type*}
    (f : ι → Scalars[S]) (n : ℕ) (M : ℝ) :
    RetainedWeightedValueBound weightOne (-(n : ℝ)) f M ↔
      ∀ i x, vectorBlockSpacing S x ^ n * ‖f i x‖ ≤ M := by
  have heq (p : Bp S) (i : ι) (x : Fine[S]) (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1) :
      1 * ‖f i x‖ ≤ blockSpacing[S,p] ^ (-(n : ℝ)) * M ↔
        vectorBlockSpacing S x ^ n * ‖f i x‖ ≤ M := by
    have hs : 0 < blockSpacing[S,p] := mul_pos (a0_pos S) (aB_pos S p)
    rw [one_mul, Real.rpow_neg hs.le, Real.rpow_natCast, ← div_eq_inv_mul,
      le_div_iff₀ (pow_pos hs _), correctionSpacing_eq S p hx, mul_comm]
  constructor
  · intro h i x
    let p : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    exact (heq p i x (mem_blk_bc S x)).mp (h p i x (mem_blk_bc S x))
  · intro h p i x hx
    exact (heq p i x hx).mpr (h i x)

private lemma correctionWeight_one {S : SeqDom} {γ : ℝ} (hγ : 0 ≤ γ) :
    landauWeightOfRate (S := S) (γ / 8) weightOne := by
  refine ⟨fun _ => zero_lt_one, fun y z => ?_⟩
  simpa only [mul_one] using
    Real.one_le_exp_iff.mpr (mul_nonneg (div_nonneg hγ (by norm_num)) (dB_nonneg S y z))

private lemma correctionSupported_mem_lieC {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
    {D : Set (Fine[S])} {f : Scalars[S]} (hf : piF0 hG D f = f) (x : Fine[S]) :
    f x ∈ G.lieC := by
  rw [← hf]
  change D.indicator (fun y => piProj hG (f y)) x ∈ G.lieC
  by_cases hx : x ∈ D
  · rw [Set.indicator_of_mem hx]
    exact proj_mem hG _
  · rw [Set.indicator_of_notMem hx]
    exact (G.lieCSubmodule hG).zero_mem

private lemma correctionGp_at_minus_two (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S])
    {γ B M : ℝ} (hγ : 0 ≤ γ) (hGlob : RetainedGlobalGreenClaims hG ΩD U₀ γ B)
    (f : Scalars[S]) (hM : 0 ≤ M) (hf : ∀ x, f x ∈ G.lieC)
    (hF : ∀ x, vectorBlockSpacing S x ^ 2 * ‖f x‖ ≤ M) :
    let D := S.ef ⁻¹' ΩD
    let F := Gp S hG (fun _ => True) logUnit U₀ 1 D
    let P := PsD S hG (fun _ => True) logUnit U₀ 1 D
    GaugeCorrectionBound S U₀ (F f) (B * M) ∧
      ∀ x, vectorBlockSpacing S x ^ 2 * ‖P f x‖ ≤ B * M := by
  intro D F P
  have hIn := (correctionWeightedValue_iff S (fun _ : Unit => f) 2 M).mpr (fun _ => hF)
  have h := hGlob.scalar weightOne (correctionWeight_one hγ) (-2) (by norm_num) f M hM hf
    (by simpa using hIn)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · have hOut := (correctionWeightedValue_iff S (fun _ : Unit => F f) 0 (B * M)).mp
      (by simpa using h.1)
    intro x
    simpa using hOut () x
  · have hOut := (correctionWeightedValue_iff S (D0L (aC S) U₀ (F f)) 1 (B * M)).mp
      (by norm_num at h ⊢; exact h.2.1)
    intro μ x
    change vectorBlockSpacing S x * ‖D0L (aC S) U₀ (F f) μ x‖ ≤ B * M
    simpa only [pow_one] using hOut μ x
  · have hOut := (correctionWeightedValue_iff S (fun _ : Unit => Lap (aC S) U₀ (F f)) 2 (B * M)).mp
      (by simpa using h.2.2.1)
    exact hOut ()
  · have hOut := (correctionWeightedValue_iff S (fun _ : Unit => P f) 2 (B * M)).mp
      (by simpa using h.2.2.2.1)
    exact hOut ()

/-- The scalar Green term maps the weighted source norm to the diamond norm. -/
theorem correctionGreen_weighted_bound (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S])
    {γ B M : ℝ} (hγ : 0 ≤ γ) (hB : 0 ≤ B) (hGlob : RetainedGlobalGreenClaims hG ΩD U₀ γ B)
    (f : Scalars[S]) (hM : 0 ≤ M) (hf : ∀ x, f x ∈ G.lieC)
    (hF : ∀ x, vectorBlockSpacing S x ^ 2 * ‖f x‖ ≤ M) :
    GaugeCorrectionBound S U₀ (correctionGreen S hG ΩD U₀ f)
      ((max 1 B * (1 + max 1 B)) * M) := by
  let D := S.ef ⁻¹' ΩD
  let P := PsD S hG (fun _ => True) logUnit U₀ 1 D
  let R := RsD S hG (fun _ => True) logUnit U₀ 1 D
  have hP := (correctionGp_at_minus_two S hG ΩD U₀ hγ hGlob f hM hf hF).2
  have hRf : ∀ x, R f x ∈ G.lieC :=
    correctionSupported_mem_lieC hG (retainedFluctuation_RsD_supported hG ΩD U₀ f)
  have hR : ∀ x, vectorBlockSpacing S x ^ 2 * ‖R f x‖ ≤ (1 + B) * M := by
    intro x
    have hPi : ‖piF0 hG D f x‖ ≤ ‖f x‖ := by
      change ‖D.indicator (fun y => piProj hG (f y)) x‖ ≤ ‖f x‖
      by_cases hx : x ∈ D
      · rw [Set.indicator_of_mem hx, RelativeAverage.piProj_self hG (hf x)]
      · rw [Set.indicator_of_notMem hx, norm_zero]
        exact norm_nonneg _
    change vectorBlockSpacing S x ^ 2 * ‖piF0 hG D f x - P f x‖ ≤ _
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans ?_
    rw [mul_add]
    have hx := (mul_le_mul_of_nonneg_left hPi (sq_nonneg (vectorBlockSpacing S x))).trans (hF x)
    exact (add_le_add hx (hP x)).trans_eq (by ring)
  have h := (correctionGp_at_minus_two S hG ΩD U₀ hγ hGlob (R f)
    (by positivity) hRf hR).1
  have hc : B * ((1 + B) * M) ≤ (max 1 B * (1 + max 1 B)) * M := by
    rw [mul_assoc]
    gcongr <;> exact le_max_right _ _
  exact ⟨fun x => (h.1 x).trans hc, fun μ x => (h.2.1 μ x).trans hc,
    fun x => (h.2.2 x).trans hc⟩

private lemma correctionVolume_cancel (S : SeqDom) (p : Bp S) :
    blockSpacing[S,p] ^ (4 : ℕ) * blockSpacing[S,p] ^ (-4 : ℤ) = 1 := by
  have hp : 0 < blockSpacing[S,p] := mul_pos (a0_pos S) (aB_pos S p)
  rw [zpow_neg]
  exact mul_inv_cancel₀ (pow_ne_zero 4 hp.ne')

private lemma correctionBlockInverse_row (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S])
    {γ B₀ M : ℝ} (hγ : 0 < γ) (hB₀ : 0 ≤ B₀)
    (hSum : S.toContSeq.r1 (1 / 2) (γ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hK : RetainedProjectionKernelClaims hG U₀ ΩD γ B₀)
    (ν : Coarse[S]) (hM : 0 ≤ M) (hν : ∀ p, ‖ν p‖ ≤ M) (p : Bp S) :
    ‖blockInvD S hG (fun _ => True) logUnit U₀ 1 (S.ef ⁻¹' ΩD) ν (toBP S p.1 p.2)‖ ≤
      B₀ * blockSpacing[S,p] ^ (-4 : ℤ) * S.toContSeq.c1 (1 / 2) (γ / 2) * M := by
  let D := S.ef ⁻¹' ΩD
  let C := blockInvD S hG (fun _ => True) logUnit U₀ 1 D
  let β := B₀ * blockSpacing[S,p] ^ (-4 : ℤ)
  let e (q : Bp S) := Real.exp (-(γ * dB S p q))
  have hβ : 0 ≤ β :=
    mul_nonneg hB₀ (zpow_nonneg (mul_pos (a0_pos S) (aB_pos S p)).le _)
  have hExpand := projectionMiddleKernel_sum hG U₀ D p (extBL S ν)
  change extBL S (C (RpL S (extBL S ν))) p.1 = _ at hExpand
  rw [RpL_extBL] at hExpand
  have hExpand' :
      C ν (toBP S p.1 p.2) =
      ∑ q : Bp S, (blockSpacing[S,q] : ℂ) ^ 4 •
        projectionMiddleKernel hG U₀ D p q (extBL S ν q.1) := by
    conv_lhs at hExpand =>
      simp only [extBL, LinearMap.coe_mk, AddHom.coe_mk, extB, dif_pos p.2]
    exact hExpand
  change ‖C ν (toBP S p.1 p.2)‖ ≤ _
  rw [hExpand']
  have hTerm (q : Bp S) :
      ‖(blockSpacing[S,q] : ℂ) ^ 4 •
        projectionMiddleKernel hG U₀ D p q (extBL S ν q.1)‖ ≤ β * e q * M := by
    let Z := ν (toBP S q.1 q.2)
    have hZ : extBL S ν q.1 = Z := dif_pos q.2
    have hq : 0 < blockSpacing[S,q] := mul_pos (a0_pos S) (aB_pos S q)
    rw [hZ, norm_smul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (a0_pos S).le, Real.norm_of_nonneg (aB_pos S q).le]
    calc
      _ ≤ blockSpacing[S,q] ^ 4 *
          (B₀ * blockSpacing[S,p] ^ (-4 : ℤ) * blockSpacing[S,q] ^ (-4 : ℤ) *
            Real.exp (-(γ * dB S p q)) * ‖Z‖) :=
        mul_le_mul_of_nonneg_left (hK.1 p q Z) (pow_nonneg hq.le _)
      _ = β * e q * ‖Z‖ := by
        calc
          _ = (blockSpacing[S,q] ^ 4 * blockSpacing[S,q] ^ (-4 : ℤ)) * (β * e q * ‖Z‖) := by
            dsimp only [β, e]
            ring
          _ = _ := by rw [correctionVolume_cancel, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hν _) (mul_nonneg hβ (Real.exp_pos _).le)
  have hRow :
      (∑ q : Bp S, e q) ≤ S.toContSeq.c1 (1 / 2) (γ / 2) := by
    refine (Finset.sum_le_sum (fun q _ => ?_)).trans
      (retained_global_row_sum hγ hSum (by linarith : γ / 2 ≤ γ) p)
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hγ.le (dB_nonneg S p q)])
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun q _ => hTerm q)).trans ?_)
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRow hβ) hM

private lemma correctionLift_source (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S])
    {γ B₀ M : ℝ} (hγ : 0 < γ) (hB₀ : 0 ≤ B₀)
    (hSum : S.toContSeq.r1 (1 / 2) (γ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hK : RetainedProjectionKernelClaims hG U₀ ΩD γ B₀)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U₀ y x ∈ G.complexified)
    (hWnorm : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      ∀ Z : Mat, ‖Ad (Wf S U₀ y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (ν : Coarse[S]) (hM : 0 ≤ M) (hν : ∀ y, ‖ν y‖ ≤ M) :
    let D := S.ef ⁻¹' ΩD
    let C := blockInvD S hG (fun _ => True) logUnit U₀ 1 D
    let f := QpseqStar S (fun _ => True) logUnit U₀ (C ν)
    (∀ x, f x ∈ G.lieC) ∧
    (∀ x, vectorBlockSpacing S x ^ 4 * ‖f x‖ ≤ 2 * B₀ * S.toContSeq.c1 (1 / 2) (γ / 2) * M) := by
  intro D C f
  have hFix : piB S hG D (C ν) = C ν := P_cinv (piB_idem S hG D) ν
  have hC (p : Coarse[S]) (hp : piB S hG D p = p) (b : BPt S) : p b ∈ G.lieC := by
    rw [← hp, piB_apply]
    split_ifs
    · exact proj_mem hG _
    · exact (G.lieCSubmodule hG).zero_mem
  have hFun (x : Fine[S]) :
      f x = Ad (Wf S U₀ (bc S.toDomSeq x) x)⁻¹ (C ν (toBP S _ (bc_mem_detB S x))) := by
    dsimp only [f]
    rw [QpseqStar_eq, QpStar, extB, dif_pos (bc_mem_detB S x)]
  constructor
  · intro x
    rw [hFun]
    exact GaugeGroup.Ad_mem_lieC hG
      (G.complexified.inv_mem (hW _ (bc_mem_detB S x) _ (mem_blk_bc S x))) (hC _ hFix _)
  · intro x
    let p : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have hs : 0 < blockSpacing[S,p] := mul_pos (a0_pos S) (aB_pos S p)
    rw [hFun, correctionSpacing_eq S p (mem_blk_bc S x)]
    calc
      _ ≤ blockSpacing[S,p] ^ 4 * (2 * ‖C ν (toBP S p.1 p.2)‖) :=
        mul_le_mul_of_nonneg_left (hWnorm _ p.2 _ (mem_blk_bc S x) _) (pow_nonneg hs.le _)
      _ ≤ blockSpacing[S,p] ^ 4 *
          (2 * (B₀ * blockSpacing[S,p] ^ (-4 : ℤ) * S.toContSeq.c1 (1 / 2) (γ / 2) * M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (correctionBlockInverse_row S hG ΩD U₀ hγ hB₀ hSum hK ν hM hν p) (by norm_num))
          (pow_nonneg hs.le _)
      _ = (blockSpacing[S,p] ^ 4 * blockSpacing[S,p] ^ (-4 : ℤ)) *
          (2 * B₀ * S.toContSeq.c1 (1 / 2) (γ / 2) * M) := by ring
      _ = _ := by rw [correctionVolume_cancel, one_mul]

/-- The lift of a determining-set datum obeys the diamond-norm bound. -/
theorem correctionLift_weighted_bound (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S])
    {γ B B₀ M : ℝ} (hγ : 0 < γ) (hB : 0 ≤ B) (hB₀ : 0 ≤ B₀)
    (hSum : S.toContSeq.r1 (1 / 2) (γ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hGlob : RetainedGlobalGreenClaims hG ΩD U₀ γ B)
    (hK : RetainedProjectionKernelClaims hG U₀ ΩD γ B₀)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U₀ y x ∈ G.complexified)
    (hWnorm : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      ∀ Z : Mat, ‖Ad (Wf S U₀ y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (ν : Coarse[S]) (hM : 0 ≤ M) (hν : ∀ y, ‖ν y‖ ≤ M) :
    GaugeCorrectionBound S U₀ (correctionLift S hG ΩD U₀ ν)
      ((2 * (max 1 B) ^ 2 * B₀ * S.toContSeq.c1 (1 / 2) (γ / 2)) * M) := by
  let D := S.ef ⁻¹' ΩD
  let F := Gp S hG (fun _ => True) logUnit U₀ 1 D
  let C := blockInvD S hG (fun _ => True) logUnit U₀ 1 D
  let f := QpseqStar S (fun _ => True) logUnit U₀ (C ν)
  let m := 2 * B₀ * S.toContSeq.c1 (1 / 2) (γ / 2) * M
  have hm : 0 ≤ m := by
    have hc := S.toContSeq.one_le_c1 (α := 1 / 2) (δ := γ / 2) (by norm_num) (by positivity)
    dsimp only [m]
    positivity
  obtain ⟨hf, hBound⟩ := correctionLift_source S hG ΩD U₀ hγ hB₀ hSum hK hW hWnorm ν hM hν
  have hIn := (correctionWeightedValue_iff S (fun _ : Unit => f) 4 m).mpr (fun _ => hBound)
  have hOnce := hGlob.scalar weightOne (correctionWeight_one hγ.le) (-4) (by norm_num)
    f m hm hf (by simpa using hIn)
  have hFWeighted := (correctionWeightedValue_iff S (fun _ : Unit => F f) 2 (B * m)).mp
    (by norm_num at hOnce ⊢; exact hOnce.1)
  have hFLie := correctionSupported_mem_lieC hG (Gp_supp S hG U₀ 1 D (fun _ => True) logUnit f).1
  have hH := (correctionGp_at_minus_two S hG ΩD U₀ hγ.le hGlob (F f)
    (mul_nonneg hB hm) hFLie (hFWeighted ())).1
  have hCoefficient : B * (B * m) ≤
      (2 * (max 1 B) ^ 2 * B₀ * S.toContSeq.c1 (1 / 2) (γ / 2)) * M := calc
    _ = B ^ 2 * m := by ring
    _ ≤ (max 1 B) ^ 2 * m := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hB (le_max_right _ _) 2) hm
    _ = _ := by dsimp only [m]; ring
  exact ⟨fun x => (hH.1 x).trans hCoefficient, fun μ x => (hH.2.1 μ x).trans hCoefficient,
    fun x => (hH.2.2 x).trans hCoefficient⟩

/-- Both scalar operators of the correction on the actual retained spaces. -/
theorem gaugeStepOperatorProperties (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S])
    {γ B B₀ : ℝ} (hγ : 0 < γ) (hB : 0 ≤ B) (hB₀ : 0 ≤ B₀)
    (hSum : S.toContSeq.r1 (1 / 2) (γ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hGlob : RetainedGlobalGreenClaims hG ΩD U₀ γ B)
    (hK : RetainedProjectionKernelClaims hG U₀ ΩD γ B₀)
    (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U₀ y x ∈ G.complexified)
    (hWnorm : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      ∀ Z : Mat, ‖Ad (Wf S U₀ y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hKD : UnitMD S hG (⟨fun _ => True, logUnit, U₀, 0, 1, S.ef ⁻¹' ΩD⟩ : Data S N)) :
    GaugeStepOperatorProperties S hG ΩD U₀ (max 1 B * (1 + max 1 B))
      (2 * (max 1 B) ^ 2 * B₀ * S.toContSeq.c1 (1 / 2) (γ / 2)) :=
  ⟨correctionLift_coarse S hG ΩD U₀ hWide hW hKD,
    correctionGreen_coarse_zero S hG ΩD U₀ hWide hW hKD,
    fun f _ => correctionGreen_weighted_bound S hG ΩD U₀ hγ.le hB hGlob f,
    fun ν _ => correctionLift_weighted_bound S hG ΩD U₀ hγ hB hB₀ hSum hGlob hK hW hWnorm ν⟩

private def correctionStarValues {ι : Type*} (f : ι → Mat) : ι → Mat :=
  fun x => (f x).conjTranspose

/-- At a real background the two scalar corrections preserve the real Lie values and the
support needed for the fixed-point space. -/
theorem gaugeStepOperators_supported_real (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S])
    (hU : U₀.IsGaugeField)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U₀ y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hK0 : SequenceSymmetry.UnitG' S hG
      (⟨fun _ => True, logUnit, U₀, 0, 1, S.ef ⁻¹' ΩD⟩ : Data S N))
    (hKD : UnitMD S hG (⟨fun _ => True, logUnit, U₀, 0, 1, S.ef ⁻¹' ΩD⟩ : Data S N)) :
    let fineProjection := piF0 hG (S.ef ⁻¹' ΩD)
    (∀ (f : Scalars[S]), (∀ x, f x ∈ G.lie) →
      fineProjection (correctionGreen S hG ΩD U₀ f) = correctionGreen S hG ΩD U₀ f ∧
        ∀ x, correctionGreen S hG ΩD U₀ f x ∈ G.lie) ∧
    (∀ (ν : Coarse[S]), (∀ y, ν y ∈ G.lie) →
      fineProjection (correctionLift S hG ΩD U₀ ν) = correctionLift S hG ΩD U₀ ν ∧
        ∀ x, correctionLift S hG ΩD U₀ ν x ∈ G.lie) := by
  intro fineProjection
  let D := S.ef ⁻¹' ΩD
  let d : Data S N := ⟨fun _ => True, logUnit, U₀, 0, 1, D⟩
  let F := Gp S hG d.inN d.log U₀ 1 D
  let R := RsD S hG d.inN d.log U₀ 1 D
  let Q := Qpseq S d.inN d.log U₀
  let Qs := QpseqStar S d.inN d.log U₀
  let PB := piB S hG D
  let C := blockInvD S hG d.inN d.log U₀ 1 D
  have hQ := Qpseq_commutes_of_unitary_transports S d rfl rfl hW
  have hQs := QpseqStar_commutes_of_unitary_transports S d rfl rfl hW
  have hF (f : Scalars[S]) : F (correctionStarValues f) = correctionStarValues (F f) :=
    GpD_cstar_of_scalar_averages S hG d hU hK0 hQ hQs f
  have hSupp (f : Scalars[S]) : fineProjection (F f) = F f :=
    (Gp_supp S hG U₀ 1 D d.inN d.log f).1
  have hPB (ν : Coarse[S]) : PB (correctionStarValues ν) = correctionStarValues (PB ν) := by
    funext y
    by_cases hy : ptOfBP S y ∈ BD S D <;>
      simp [PB, piB, correctionStarValues, hy, proj_conjTranspose]
  have hQp (v : Scalars[S]) : Q (correctionStarValues v) = correctionStarValues (Q v) := hQ v
  have hQsp (ν : Coarse[S]) : Qs (correctionStarValues ν) = correctionStarValues (Qs ν) := hQs ν
  have hM (ν : Coarse[S]) :
      Mop F Q Qs (correctionStarValues ν) = correctionStarValues (Mop F Q Qs ν) := by
    simp only [Mop, LinearMap.comp_apply, hQsp, hF, hQp]
  have hC (ν : Coarse[S]) : C (correctionStarValues ν) = correctionStarValues (C ν) :=
    cinv_commutes PB (Mop F Q Qs) correctionStarValues (piB_idem S hG D) hKD hPB hM ν
  constructor
  · intro f hf
    have hR := retained_landau_RsD_mem_lie hG ΩD U₀ hU hW hK0 hKD f hf
    have hRstar : correctionStarValues (R f) = R f := funext fun x => (hR x).1
    have hRFstar := hF (R f)
    rw [hRstar] at hRFstar
    exact ⟨hSupp (R f), fun x => retained_lie_of_hermitian
      (correctionSupported_mem_lieC hG (hSupp (R f)) x) (congrFun hRFstar x).symm⟩
  · intro ν hν
    let g := F (F (Qs (C ν)))
    have hg : F (F (Qs (C (correctionStarValues ν)))) = correctionStarValues g := by
      rw [hC, hQsp, hF, hF]
    rw [show correctionStarValues ν = ν from funext fun y => (hν y).1] at hg
    exact ⟨hSupp (F (Qs (C ν))), fun x => retained_lie_of_hermitian
      (correctionSupported_mem_lieC hG (hSupp (F (Qs (C ν)))) x) (congrFun hg x).symm⟩

end

end CoreLean.RetainedGauge
