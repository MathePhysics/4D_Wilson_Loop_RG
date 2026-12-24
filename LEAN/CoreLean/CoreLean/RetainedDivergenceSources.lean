module

public import CoreLean.RetainedLandauDivergenceCanonicalBounds
public import CoreLean.RetainedDivergenceSourcesLadder

@[expose] public section

/-! Sources in divergence form on the physical retained lattice. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SFBounds SmallFieldBlocks
  PairConcrete Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "TwoForms" => Form2 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "oneField[" f "]" => (fun _ : Unit => f)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "spacing[" y "]" => (a0 S * aB S y)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1

/-- The transported forward translate in the backward-source identity. -/
def retainedDivergenceTranslate (V : Config N (SequenceAverages.N0 S))
    (μ : Fin 4) (ψ : Scalars) : Scalars :=
  fun x => -Ad (V μ x) (ψ (x + unit _ μ))

/-- All four assertions of the divergence-source lemma. The scalar and
tensor sources live on the full fine lattice. -/
structure RetainedDivergenceSourcesClaims {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (w : Bp S → ℝ) (β EL Bg Bh Bph : ℝ) : Prop where
  translate : ∀ (μ : Fin 4) (ψ : Scalars),
    Dfw (aC S) V μ ψ = Dbw (aC S) V μ (retainedDivergenceTranslate V μ ψ) ∧
    landauLocalHolderNorm V w β (-2) oneField[retainedDivergenceTranslate V μ ψ] ≤
      20 * (S.L : ℝ)^2 * EL * landauLocalHolderNorm V w β (-2) oneField[ψ]
  vector : ∀ (K : TwoForms) (ψ : Scalars),
    let F := GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
    landauFieldNorm V w (F (Ds2 (aC S) V K)) ≤
      3 * (Bg + Bh) * landauLocalHolderNorm V w β (-2) (fun i : Fin 4 × Fin 4 => K i.1 i.2) ∧
    landauFieldNorm V w (F (D0L (aC S) V ψ)) ≤
      80 * (S.L : ℝ)^2 * EL * (Bg + Bh) * landauLocalHolderNorm V w β (-2) oneField[ψ]
  scalar : ∀ (f : Scalars), (∀ x, f x ∈ G.lieC) →
    let D := S.ef ⁻¹' ΩD
    let P := PsD S hG (fun _ => True) logM V 1 D
    let G' := Gp S hG (fun _ => True) logM V 1 D
    landauLocalHolderNorm V w β (-2) oneField[P f] ≤
      4 * EL * Bg * landauValueNorm w (-2) oneField[f] ∧
    landauLocalHolderNorm V w β (-2) oneField[G' f] ≤
      4 * EL * Bg * landauValueNorm w (-4) oneField[f] ∧
    ∀ μ : Fin 4,
      landauLocalHolderNorm V w β (-2) oneField[G' (Dbw (aC S) V μ f)] ≤
        Bph * landauValueNorm w (-3) oneField[f]
  gauge : ∀ (A : Forms), (∀ i x, A i x ∈ G.lieC) →
    let D := S.ef ⁻¹' ΩD
    let R := RsD S hG (fun _ => True) logM V 1 D
    let G' := Gp S hG (fun _ => True) logM V 1 D
    let f := Ds1L (aC S) V A
    let gaugeFn := G' (R f)
    let LR := 8 * EL * (1 + Bg)
    landauValueNorm w (-2) oneField[f] ≤ 8 * EL * landauFieldNorm V w A ∧
    landauValueNorm w (-2) oneField[R f] ≤ LR * landauFieldNorm V w A ∧
    landauValueNorm w 0 oneField[gaugeFn] ≤ Bg * LR * landauFieldNorm V w A ∧
    landauValueNorm w (-1) (D0L (aC S) V gaugeFn) ≤ Bg * LR * landauFieldNorm V w A

/-- The sources-in-divergence-form lemma with the coefficients from the
global weighted and Hölder estimates. -/
def RetainedDivergenceSourcesTheorem : Prop :=
  ∀ {G : GaugeGroup N} (hG : G.LieInput) {ΩD : Set (Tor (ellT S.L S.mT))}
    (U : Config N (SequenceAverages.N0 S)) (X : Forms) {α β r B₀ Bβ B'₀ B'β : ℝ},
    WideDom S (S.ef ⁻¹' ΩD) → 21 * S.L ≤ S.R → 2 ≤ S.mM →
    (∀ μ x, (U μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) →
    32 * (S.L : ℝ) * α ≤ 1 → RegA S.toDomSeq X α →
    let V := expMul 1 X U
    (∀ μ x, V μ x ∈ G.complexified) →
    (∀ j, 0 < j → j ≤ S.k → LatticePaths.PlaqBound V (S.toDomSeq.Ω j)
      ((1 / 4 : ℝ) * (a0 S / sp S.L S.k j)^2)) →
    PhysicalPropagatorBounds hG ΩD U V r β β B₀ Bβ B'₀ B'β →
    0 < r → 0 < β → β < 1 → 0 ≤ B₀ → 0 ≤ Bβ → 0 ≤ B'₀ →
    32 * Real.log S.L / r ≤ RM → S.toContSeq.r1 (1 / 2) (r / 2) ≤ RM →
    (S.L : ℝ)^2 ≤ RM →
    ∀ w : Bp S → ℝ, landauWeightOfRate (r / 8) w →
      RetainedDivergenceSourcesClaims hG ΩD V w β (retainedHolderNeighbourConstant S r)
        (retainedGlobalBoundConstant S r B₀) (retainedGlobalMixedHolderConstant S r B₀ B'₀)
        (retainedGlobalSourceHolderConstant S r B₀ Bβ)

omit [NeZero N] in
theorem retained_divergence_translate_identity (V : Config N (SequenceAverages.N0 S))
    (μ : Fin 4) (ψ : Scalars) :
    Dfw (aC S) V μ ψ = Dbw (aC S) V μ (retainedDivergenceTranslate V μ ψ) := by
  funext x
  simp only [Dfw, Dbw, retainedDivergenceTranslate, Config.val, Bool.false_eq_true, ite_false,
    sub_add_cancel, Ad_neg, Ad_inv_Ad]
  rw [sub_neg_eq_add, sub_eq_add_neg]
  congr 1
  abel

private theorem retained_divergence_value_nonneg {ι : Type} [Finite ι] [Nonempty ι]
    (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) (σ : ℝ) (f : ι → Scalars) :
    0 ≤ landauValueNorm w σ f := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (mul_nonneg (mul_nonneg (hw _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S 0).le _))
    (norm_nonneg _)).trans (landauValue_sample_le w σ f i 0)

private theorem retained_divergence_pointwise_bound {ι : Type} [Finite ι]
    (w : Bp S → ℝ) (σ : ℝ) (f : ι → Scalars) :
    RetainedWeightedValueBound w σ f (landauValueNorm w σ f) := by
  intro y i x hx
  have hbc : (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) = y :=
    Subtype.ext (bc_of_mem_blk S.toDomSeq y.2 hx)
  have hwt : landauSiteWeight w x = w y := congrArg w hbc
  have hsp : vectorBlockSpacing S x = spacing[y] := by
    trans spacing[⟨bc S.toDomSeq x, bc_mem_detB S x⟩]
    · unfold vectorBlockSpacing aB
      rw [sc_bc]
    · rw [hbc]
  have hp := mul_pos (a0_pos S) (aB_pos S y)
  have hb := landauValue_sample_le w σ f i x
  rw [hwt, hsp] at hb
  have hm := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hp.le σ)
  calc
    _ = (spacing[y]^σ * spacing[y]^(-σ)) * (w y * ‖f i x‖) := by
      rw [← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero, one_mul]
    _ = spacing[y]^σ * (w y * spacing[y]^(-σ) * ‖f i x‖) := by ring
    _ ≤ _ := hm

private theorem retained_divergence_local_nonneg {ι : Type} [Finite ι]
    (V : Config N (SequenceAverages.N0 S)) (w : Bp S → ℝ) (hw : ∀ y, 0 < w y)
    (β σ : ℝ) (f : ι → Scalars) : 0 ≤ landauLocalHolderNorm V w β σ f := by
  let y : Bp S := ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩
  obtain ⟨A, H, hA, hH, h, _, _⟩ := local_box_envelopes V w hw β σ f y
  exact nonneg_of_mul_nonneg_right ((mul_nonneg (hw y).le (add_nonneg hA hH)).trans h)
    (Real.rpow_pos_of_pos (mul_pos (a0_pos S) (aB_pos S y)) _)

/-- The tensor divergence and scalar gradient estimates in clause (ii). -/
theorem retained_divergence_sources_vector {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (U : Config N (SequenceAverages.N0 S)) (X : Forms)
    {α β r B₀ Bβ B'₀ B'β : ℝ}
    (hU : ∀ μ x, (U μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hα : 32 * (S.L : ℝ) * α ≤ 1) (hReg : RegA S.toDomSeq X α)
    (hProp : PhysicalPropagatorBounds hG ΩD U (expMul 1 X U) r β β B₀ Bβ B'₀ B'β)
    (hr : 0 < r) (hβ : 0 < β) (hβ₁ : β ≤ 1) (hB₀ : 0 ≤ B₀) (hB'₀ : 0 ≤ B'₀)
    (hSep : 32 * Real.log S.L / r ≤ RM) (hSum : S.toContSeq.r1 (1 / 2) (r / 2) ≤ RM)
    (hRM : (S.L : ℝ)^2 ≤ RM) (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w) :
    ∀ (K : TwoForms) (ψ : Scalars),
      let V := expMul 1 X U
      let F := GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
      let E := retainedHolderNeighbourConstant S r
      let B := retainedGlobalBoundConstant S r B₀ + retainedGlobalMixedHolderConstant S r B₀ B'₀
      landauFieldNorm V w (F (Ds2 (aC S) V K)) ≤
        3 * B * landauLocalHolderNorm V w β (-2) (fun i : Fin 4 × Fin 4 => K i.1 i.2) ∧
      landauFieldNorm V w (F (D0L (aC S) V ψ)) ≤
        80 * (S.L : ℝ)^2 * E * B * landauLocalHolderNorm V w β (-2) oneField[ψ] := by
  intro K ψ V F E B
  have hM₂ := retained_divergence_local_nonneg V w hw.1 β (-2) (fun i : Fin 4 × Fin 4 => K i.1 i.2)
  have hM₀ := retained_divergence_local_nonneg V w hw.1 β (-2) oneField[ψ]
  obtain ⟨hK, hψ⟩ := retained_landau_canonical_divergence_responses hG U X hU hα hReg
    hProp.vector hr hβ hβ₁ hB₀ hB'₀ hSep hSum hRM w hw K ψ hM₂ hM₀ le_rfl le_rfl
  have hB : 0 ≤ B := by
    unfold B retainedGlobalMixedHolderConstant retainedGlobalBoundConstant Summation.ContSeq.c1
    positivity
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hE : 1 ≤ E := by
    apply one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL)
    exact Real.one_le_exp (by positivity)
  have hC : (1 : ℝ) ≤ 80 * (S.L : ℝ)^2 * E :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hL)) hE
  exact ⟨hK.trans (mul_le_mul_of_nonneg_right (by linarith) hM₂),
    hψ.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hB hC) hM₀)⟩

omit [NeZero N] in
private theorem retained_divergence_Ds1L_single (V : Config N (SequenceAverages.N0 S))
    (μ : Fin 4) (f : Scalars) : Ds1L (aC S) V (Pi.single μ f) = Dbw (aC S) V μ f := by
  funext x
  simp only [Ds1L_apply, Ds1]
  rw [Finset.sum_eq_single μ (fun i _ hi => by rw [Pi.single_eq_of_ne hi]; simp [Dbw, Ad])
    (fun h => absurd (Finset.mem_univ μ) h), Pi.single_eq_same]

/-- The projection and scalar Green estimates in clause (iii). -/
theorem retained_divergence_sources_scalar {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)} {r β Bg Bh Bph : ℝ}
    (hBounds : RetainedGlobalGreenClaims hG ΩD V r Bg)
    (hHolder : RetainedGlobalHolderClaims hG ΩD V r β β Bh Bph)
    (hBg : 0 ≤ Bg) (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w) :
    ∀ (f : Scalars), (∀ x, f x ∈ G.lieC) →
      let D := S.ef ⁻¹' ΩD
      let P := PsD S hG (fun _ => True) logM V 1 D
      let G' := Gp S hG (fun _ => True) logM V 1 D
      let E := retainedHolderNeighbourConstant S r
      landauLocalHolderNorm V w β (-2) oneField[P f] ≤ 4 * E * Bg * landauValueNorm w (-2) oneField[f] ∧
      landauLocalHolderNorm V w β (-2) oneField[G' f] ≤ 4 * E * Bg * landauValueNorm w (-4) oneField[f] ∧
      ∀ μ : Fin 4, landauLocalHolderNorm V w β (-2) oneField[G' (Dbw (aC S) V μ f)] ≤
        Bph * landauValueNorm w (-3) oneField[f] := by
  intro f hf D P G' E
  let M (σ : ℝ) := landauValueNorm w σ oneField[f]
  have hM (σ : ℝ) : 0 ≤ M σ := retained_divergence_value_nonneg w hw.1 σ oneField[f]
  have hW (σ : ℝ) : RetainedWeightedValueBound w σ oneField[f] (M σ) :=
    retained_divergence_pointwise_bound w σ oneField[f]
  have hp := hBounds.scalar w hw (-2) (by norm_num) f (M (-2)) (hM _) hf (hW _)
  have hg := hBounds.scalar w hw (-4) (by norm_num) f (M (-4)) (hM _) hf (hW _)
  have hP := hHolder.scalarField w hw (-2) (by norm_num) (by norm_num) (P f)
    (Bg * M (-2)) (Bg * M (-2)) (mul_nonneg hBg (hM _)) (mul_nonneg hBg (hM _)) hp.2.2.2.1 hp.2.2.2.2
  have hG' := hHolder.scalarField w hw (-2) (by norm_num) (by norm_num) (G' f)
    (Bg * M (-4)) (Bg * M (-4)) (mul_nonneg hBg (hM _)) (mul_nonneg hBg (hM _))
    (by convert hg.1 using 1; norm_num) (by convert hg.2.1 using 1; norm_num)
  refine ⟨hP.trans_eq (by ring), hG'.trans_eq (by ring), ?_⟩
  intro μ
  have hLie : ∀ i x, (Pi.single (M := fun _ : Fin 4 => Scalars) μ f : Forms) i x ∈ G.lieC := by
    intro i x
    by_cases hi : i = μ
    · subst i
      simpa only [Pi.single_eq_same] using hf x
    · simp only [Pi.single_eq_of_ne hi, Pi.zero_apply]
      exact (GaugeGroup.lieCSubmodule hG).zero_mem
  have hSingle : RetainedWeightedValueBound w (-3) (Pi.single μ f : Forms) (M (-3)) := by
    intro y i x hx
    by_cases hi : i = μ
    · subst i
      simpa only [Pi.single_eq_same] using hW (-3) y () x hx
    · simp only [Pi.single_eq_of_ne hi, Pi.zero_apply, norm_zero, mul_zero]
      exact mul_nonneg (Real.rpow_nonneg (mul_pos (a0_pos S) (aB_pos S y)).le _) (hM _)
  have h := hHolder.scalarSource w hw (-3) (by norm_num) (by norm_num) (Pi.single μ f)
    (M (-3)) (hM _) hLie hSingle
  change landauLocalHolderNorm V w β ((-3 : ℝ) + 1) oneField[G' (Ds1L (aC S) V (Pi.single μ f))] ≤ _ at h
  norm_num only at h
  rw [retained_divergence_Ds1L_single V μ f] at h
  exact h

/-- The divergence, its retained remainder, and the gauge function in clause (iv). -/
theorem retained_divergence_sources_gauge {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r β B₀ Bβ B'₀ B'β : ℝ}
    (hProp : PhysicalPropagatorBounds hG ΩD U V r β β B₀ Bβ B'₀ B'β)
    (hr : 0 < r) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ)
    (hSep : 32 * Real.log S.L / r ≤ RM) (hSum : S.toContSeq.r1 (1 / 2) (r / 2) ≤ RM)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w)
    (hTrans : ∀ y : Bp S, VectorBlockTransports S V y 2) (hV : ∀ μ x, V μ x ∈ G.complexified) :
    ∀ (A : Forms), (∀ i x, A i x ∈ G.lieC) →
      let D := S.ef ⁻¹' ΩD
      let R := RsD S hG (fun _ => True) logM V 1 D
      let G' := Gp S hG (fun _ => True) logM V 1 D
      let f := Ds1L (aC S) V A
      let gaugeFn := G' (R f)
      let E := retainedHolderNeighbourConstant S r
      let Bg := retainedGlobalBoundConstant S r B₀
      let LR := 8 * E * (1 + Bg)
      landauValueNorm w (-2) oneField[f] ≤ 8 * E * landauFieldNorm V w A ∧
      landauValueNorm w (-2) oneField[R f] ≤ LR * landauFieldNorm V w A ∧
      landauValueNorm w 0 oneField[gaugeFn] ≤ Bg * LR * landauFieldNorm V w A ∧
      landauValueNorm w (-1) (D0L (aC S) V gaugeFn) ≤ Bg * LR * landauFieldNorm V w A := by
  intro A hA D R G' f gaugeFn E Bg LR
  let c := S.toContSeq.c1 (1 / 2) (r / 2)
  let B := (S.L : ℝ)^(4 : ℝ) * B₀ * c
  have hc : 0 ≤ c := by dsimp only [c, Summation.ContSeq.c1]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hE : 0 ≤ E := by dsimp only [E, retainedHolderNeighbourConstant]; positivity
  have hScale : 4 * Real.log S.L ≤ (r / 8) * RM := by
    have h := (div_le_iff₀ hr).1 hSep
    nlinarith only [h]
  have hBBg : B ≤ Bg := (retained_landau_vertex_coefficients_le_global S hr.le hB₀ hBβ).1
  have hLR : 8 * E * (1 + B) ≤ LR :=
    mul_le_mul_of_nonneg_left (add_le_add_right hBBg _) (by positivity)
  have hCoeff : B * (8 * E * (1 + B)) ≤ Bg * LR :=
    mul_le_mul hBBg hLR (by positivity) (hB.trans hBBg)
  have hN : 0 ≤ landauFieldNorm V w A :=
    (retained_divergence_value_nonneg w hw.1 (-1) A).trans (le_max_left _ _)
  have h := retained_landau_gauge_weighted_envelopes hG hr hProp hScale hRM hB₀ hc
    (retained_global_row_sum hr hSum le_rfl) w hw hTrans hV A 0 hA
  have hTwo : (-(-2 : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply landauValueNorm_le <;> intro i x
  · rw [hTwo, Real.rpow_natCast]
    exact (h x).1
  · have hh := (h x).2.1
    change _ ≤ (8 * E * (1 + B)) * landauFieldNorm V w A at hh
    simpa only [hTwo, Real.rpow_natCast] using hh.trans (mul_le_mul_of_nonneg_right hLR hN)
  · have hh := (h x).2.2.1
    change landauSiteWeight w x * ‖gaugeFn x‖ ≤ B * (8 * E * (1 + B)) * landauFieldNorm V w A at hh
    simpa only [neg_zero, Real.rpow_zero, mul_one] using hh.trans (mul_le_mul_of_nonneg_right hCoeff hN)
  · have hh := (h x).2.2.2.1 true i
    rw [physicalScalarDifference_apply, ite_eq_left (by rfl : true = true)] at hh
    change landauSiteWeight w x * vectorBlockSpacing S x * ‖D0L (aC S) V gaugeFn i x‖ ≤
      B * (8 * E * (1 + B)) * landauFieldNorm V w A at hh
    simpa only [neg_neg, Real.rpow_one] using hh.trans (mul_le_mul_of_nonneg_right hCoeff hN)

private theorem retained_dinf_translate_unit_le (x z : Fine) (μ : Fin 4) :
    Blocks.dinf (x + unit _ μ) z ≤ Blocks.dinf x z + 1 := by
  have hb := d1_plus (⟨x, μ, true⟩ : Bond (SequenceAverages.N0 S))
  change Blocks.d1 x (x + unit _ μ) ≤ 1 at hb
  have hd := (Blocks.dinf_le_d1 x (x + unit _ μ)).trans hb
  rw [Blocks.dinf_comm] at hd
  exact (Blocks.dinf_triangle (x + unit _ μ) x z).trans (by omega)

private theorem retained_shortest_translate {x x' : Fine} {γ : List (Bond (SequenceAverages.N0 S))}
    (hγ : IsShortest x x' γ) (e : Fine) :
    IsShortest (x + e) (x' + e) (γ.map (Bond.shift · e)) := by
  have hPath : ∀ (η : List (Bond (SequenceAverages.N0 S))) (z : Fine),
      LatticePaths.Chain z η → IsPath z η := by
    intro η z h
    induction η generalizing z with
    | nil => trivial
    | cons b η ih => exact ⟨h.1, ih b.plus h.2⟩
  refine ⟨hPath _ _ (LatticePaths.chain_shift e γ x (isPath_chain hγ.1)), ?_, ?_⟩
  · rw [pend_eq_endpt, LatticePaths.endpt_shift, ← pend_eq_endpt, hγ.2.1]
  · rw [List.length_map, hγ.2.2, d1_add_add]

private theorem retained_divergence_short_ladder
    (U : Config N (SequenceAverages.N0 S)) (X : Forms) {α : ℝ}
    (hU : ∀ μ x, (U μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hα : 32 * (S.L : ℝ) * α ≤ 1) (hReg : RegA S.toDomSeq X α)
    (hPlaq : ∀ j, 0 < j → j ≤ S.k → LatticePaths.PlaqBound (expMul 1 X U) (S.toDomSeq.Ω j)
      ((1 / 4 : ℝ) * (a0 S / sp S.L S.k j)^2))
    (hRM : 2 * (S.L : ℝ) ≤ RM) (y : Bp S)
    {x x' : Fine} {γ : List (Bond (SequenceAverages.N0 S))} (hγ : IsShortest x x' γ)
    (hx : Blocks.dinf x y.1 ≤ S.L ^ S.toDomSeq.sc y.1) (hLen₀ : 1 ≤ γ.length)
    (hLen : 2 * γ.length * S.L ≤ S.L ^ S.toDomSeq.sc y.1) (μ : Fin 4) (Z : Mat) :
    let V := expMul 1 X U
    ‖Ad (V μ x * V.hol (γ.map (Bond.shift · (unit _ μ)))) Z -
      Ad (V.hol γ * V μ x') Z‖ ≤
      4 * (S.L : ℝ)^2 * ((γ.length : ℝ) / aB S y) * (‖Z‖ / aB S y) := by
  intro V
  let j := S.toDomSeq.sc y.1
  let ρ := S.L ^ j
  let R := S.toDomSeq.Ω (j - 1)
  have hL3 := S.three_le_L
  have hj : j ≤ S.toDomSeq.k := S.toDomSeq.sc_le y.1
  have hj₀ : 2 ≤ j := by
    by_contra! h
    have hPow := Nat.pow_le_pow_right S.Lpos (show j ≤ 1 by omega)
    rw [pow_one] at hPow
    have hTwo := (Nat.mul_le_mul_right S.L (show 2 ≤ 2 * γ.length by omega)).trans hLen
    change 2 * S.L ≤ S.L ^ j at hTwo
    omega
  have hρ : ρ = S.L ^ (j - 1) * S.L := by
    dsimp only [ρ]
    conv_lhs => rw [show j = (j - 1) + 1 by omega]
    rw [pow_succ]
  have hLen' : γ.length + 2 ≤ ρ := by
    change 2 * γ.length * S.L ≤ ρ at hLen
    nlinarith [Nat.mul_le_mul_left (2 * γ.length) hL3]
  have hY : y.1 ∈ S.toDomSeq.Ω j := (S.toDomSeq.mem_iff y.1 j).2 le_rfl
  have hFar (z : Fine) (hz : Blocks.d1 x z ≤ γ.length) : z ∈ R ∧ z + unit _ μ ∈ R := by
    have hline := Blocks.dinf_triangle z x y.1
    have hℓ := Blocks.dinf_le_d1 x z
    rw [Blocks.dinf_comm z x] at hline
    have hshift := retained_dinf_translate_unit_le z y.1 μ
    have hdist : Blocks.dinf z y.1 ≤ 2 * ρ := by change Blocks.dinf x y.1 ≤ ρ at hx; omega
    have hdist' : Blocks.dinf (z + unit _ μ) y.1 ≤ 2 * ρ := by
      change Blocks.dinf x y.1 ≤ ρ at hx
      omega
    have hRM' : 2 * (ρ : ℝ) ≤ S.toDomSeq.RM * (S.toDomSeq.L : ℝ)^(j - 1) := by
      rw [toDomSeq_RM, toDomSeq_L, hρ, Nat.cast_mul, Nat.cast_pow]
      have h := mul_le_mul_of_nonneg_left hRM (pow_nonneg (Nat.cast_nonneg S.L) (j - 1))
      nlinarith only [h]
    exact ⟨mem_prev S.toDomSeq hY ((by exact_mod_cast hdist : (Blocks.dinf z y.1 : ℝ) ≤ 2 * ρ).trans hRM'),
      mem_prev S.toDomSeq hY ((by exact_mod_cast hdist' : (Blocks.dinf (z + unit _ μ) y.1 : ℝ) ≤ 2 * ρ).trans hRM')⟩
  have hCorners : LatticePaths.LadderIn R (unit _ μ) γ := by
    intro b hb
    obtain ⟨h₀, h₁⟩ := path_ends hγ.1 b hb
    exact ⟨(hFar _ h₀).1, (hFar _ h₁).1, (hFar _ h₀).2, (hFar _ h₁).2⟩
  have hTrans (η : List (Bond (SequenceAverages.N0 S)))
      (hη : ∀ b ∈ η, b.site ∈ R ∧ b.plus ∈ R) (hsize : η.length ≤ ρ) (Z' : Mat) :
      ‖Ad (V.hol η) Z'‖ ≤ 2 * ‖Z'‖ :=
    two_bound S.toDomSeq normLike_opNorm X U hU hα hReg (alpha_nonneg S.toDomSeq hReg) hj hη hsize Z'
  have hρ₀ : (0 : ℝ) < ρ := by exact_mod_cast (pow_pos S.Lpos j)
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hRatio : a0 S / sp S.L S.k (j - 1) = S.L / (ρ : ℝ) := by
    rw [hρ, Nat.cast_mul, Nat.cast_pow, sp]
    change a0 S / ((S.L : ℝ)^(j - 1) * a0 S) = S.L / ((S.L : ℝ)^(j - 1) * S.L)
    field_simp [hL₀.ne', (a0_pos S).ne']
  let δ : ℝ := (1 / 4) * (S.L / (ρ : ℝ))^2
  have hSize : (S.L : ℝ) ≤ ρ := by
    rw [hρ, Nat.cast_mul, Nat.cast_pow]
    exact le_mul_of_one_le_left hL₀.le (one_le_pow₀ (by exact_mod_cast S.Lpos))
  have hδ : δ ≤ 1 / 2 := by
    have hRate : (S.L : ℝ) / ρ ≤ 1 := (div_le_one hρ₀).2 hSize
    have h : ((S.L : ℝ) / ρ)^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (div_nonneg hL₀.le hρ₀.le) hRate 2
    dsimp only [δ]
    linarith
  have hP : LatticePaths.PlaqBound V R δ := by
    have h := hPlaq (j - 1) (by omega) (by change j - 1 ≤ S.toDomSeq.k; omega)
    rwa [hRatio] at h
  have h := retained_shift_ladder_bound V (by dsimp only [δ]; positivity) hδ hP hTrans μ γ x hγ.1 hCorners hLen' Z
  rw [← pend_eq_endpt, hγ.2.1] at h
  refine h.trans_eq ?_
  rw [show aB S y = (ρ : ℝ) by simp only [aB, ρ, j, Nat.cast_pow]]
  dsimp only [δ]
  ring

private theorem retained_divergence_short_ladder_oriented
    (U : Config N (SequenceAverages.N0 S)) (X : Forms) {α : ℝ}
    (hU : ∀ μ x, (U μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hα : 32 * (S.L : ℝ) * α ≤ 1) (hReg : RegA S.toDomSeq X α)
    (hPlaq : ∀ j, 0 < j → j ≤ S.k → LatticePaths.PlaqBound (expMul 1 X U) (S.toDomSeq.Ω j)
      ((1 / 4 : ℝ) * (a0 S / sp S.L S.k j)^2))
    (hRM : 3 * (S.L : ℝ) ≤ RM) (y : Bp S)
    {x x' : Fine} {γ : List (Bond (SequenceAverages.N0 S))} (hγ : IsShortest x x' γ)
    (hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1)
    (hx' : Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1)
    (hLen₀ : 1 ≤ γ.length) (hLen : 2 * γ.length * S.L ≤ S.L ^ S.toDomSeq.sc y.1)
    (μ : Fin 4) (b : Bool) (Z : Mat) :
    let V := expMul 1 X U
    let e := if b then unit _ μ else -(unit _ μ : Fine)
    ‖Ad (V.val ⟨x, μ, b⟩ * V.hol (γ.map (Bond.shift · e))) Z -
      Ad (V.hol γ * V.val ⟨x', μ, b⟩) Z‖ ≤
        4 * (S.L : ℝ)^2 * ((γ.length : ℝ) / aB S y) * ‖Z‖ := by
  intro V e
  have hRM₂ : 2 * (S.L : ℝ) ≤ RM :=
    (by linarith [Nat.cast_nonneg (α := ℝ) S.L] : 2 * (S.L : ℝ) ≤ 3 * S.L).trans hRM
  have ha := aB_pos S y
  have hc : 0 ≤ 4 * (S.L : ℝ)^2 * ((γ.length : ℝ) / aB S y) := by positivity
  cases b with
  | true =>
    have h := retained_divergence_short_ladder U X hU hα hReg hPlaq hRM₂ y hγ hx.le hLen₀ hLen μ Z
    have hRadius : 1 ≤ aB S y := one_le_pow₀ (by exact_mod_cast S.Lpos)
    exact h.trans (mul_le_mul_of_nonneg_left (div_le_self (norm_nonneg _) hRadius) hc)
  | false =>
    let s : Fine := unit _ μ
    let z := x - s
    let z' := x' - s
    let η := γ.map (Bond.shift · (-s))
    have hEta : IsShortest z z' η := by
      simpa only [z, z', η, sub_eq_add_neg] using retained_shortest_translate hγ (-s)
    have hEtaLen : η.length = γ.length := by simp only [η, List.length_map]
    have hz : Blocks.dinf z y.1 ≤ S.L ^ S.toDomSeq.sc y.1 := by
      have hn : Blocks.dinf z x ≤ 1 := dinf_sub_unit x μ
      exact (Blocks.dinf_triangle z x y.1).trans (by omega)
    have hShift : η.map (Bond.shift · s) = γ := by
      dsimp only [η]
      have he : (Bond.shift · s) ∘ (Bond.shift · (-s)) = id := by
        funext c
        cases c
        simp [Function.comp_apply, Bond.shift, add_assoc]
      rw [List.map_map, he, List.map_id]
    let A := V μ z
    let B := V μ z'
    let X' := Ad B⁻¹ Z
    have hTr := vectorBlockTransports_expMul hRM X U hU hα hReg
    have hInv (u : Fine) (hu : Blocks.dinf u y.1 < S.L ^ S.toDomSeq.sc y.1) (M : Mat) :
        ‖Ad (V μ (u - s))⁻¹ M‖ ≤ 2 * ‖M‖ := by
      have hOne : 1 ≤ S.L ^ S.toDomSeq.sc y.1 := pow_pos S.Lpos _
      have hh := hTr y u [⟨u, μ, false⟩] (Or.inl hu)
        (by simp [Transports.IsPath]) (by simpa only [List.length_singleton] using hOne) M
      simpa only [LatticePaths.hol_cons, LatticePaths.hol_nil, mul_one, Config.val, Bool.false_eq_true,
        ite_false, s] using hh
    have hPrecise := retained_divergence_short_ladder U X hU hα hReg hPlaq hRM₂ y hEta hz
      (by rwa [hEtaLen]) (by rwa [hEtaLen]) μ X'
    rw [hShift, hEtaLen] at hPrecise
    have hAdj := hInv x hx (Ad (A * V.hol γ) X' - Ad (V.hol η * B) X')
    change ‖Ad A⁻¹ (Ad (A * V.hol γ) X' - Ad (V.hol η * B) X')‖ ≤ _ at hAdj
    have hLeft : A⁻¹ * (A * V.hol γ) * B⁻¹ = V.hol γ * B⁻¹ := by group
    have hRight : A⁻¹ * (V.hol η * B) * B⁻¹ = A⁻¹ * V.hol η := by group
    have hRewrite :
        Ad A⁻¹ (Ad (A * V.hol γ) X' - Ad (V.hol η * B) X') =
          -(Ad (A⁻¹ * V.hol η) Z - Ad (V.hol γ * B⁻¹) Z) := by
      have hl : Ad A⁻¹ (Ad (A * V.hol γ) X') = Ad (V.hol γ * B⁻¹) Z := by
        dsimp only [X']
        rw [← Ad_mul, ← Ad_mul, hLeft]
      have hr : Ad A⁻¹ (Ad (V.hol η * B) X') = Ad (A⁻¹ * V.hol η) Z := by
        dsimp only [X']
        rw [← Ad_mul, ← Ad_mul, hRight]
      rw [Ad_sub, hl, hr]
      abel
    rw [hRewrite, norm_neg] at hAdj
    change ‖Ad (A⁻¹ * V.hol η) Z - Ad (V.hol γ * B⁻¹) Z‖ ≤ _
    have hRadius : 4 ≤ aB S y := by
      have hR : 4 ≤ S.L ^ S.toDomSeq.sc y.1 := by
        have hL := S.three_le_L
        exact (show 4 ≤ 2 * S.L by omega).trans
          ((Nat.mul_le_mul_right _ (show 2 ≤ 2 * γ.length by omega)).trans hLen)
      unfold aB
      exact_mod_cast hR
    have hNorm : ‖X'‖ ≤ 2 * ‖Z‖ := hInv x' hx' Z
    have hFour : 4 * (‖Z‖ / aB S y) ≤ ‖Z‖ := by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ ha).2 (by
        simpa only [mul_comm (aB S y) ‖Z‖] using mul_le_mul_of_nonneg_right hRadius (norm_nonneg Z))
    refine (hAdj.trans (mul_le_mul_of_nonneg_left hPrecise (by norm_num))).trans ?_
    change 2 * ((4 * (S.L : ℝ)^2 * ((γ.length : ℝ) / aB S y)) *
      (‖X'‖ / aB S y)) ≤ _
    calc
      _ ≤ 2 * ((4 * (S.L : ℝ)^2 * ((γ.length : ℝ) / aB S y)) *
          ((2 * ‖Z‖) / aB S y)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hNorm ha.le) hc) (by norm_num)
      _ = (4 * (S.L : ℝ)^2 * ((γ.length : ℝ) / aB S y)) * (4 * (‖Z‖ / aB S y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hFour hc

/-- Parallel transport along one oriented bond, applied to the
translated scalar field. -/
def retainedDivergenceOrientedTranslate (V : Config N (SequenceAverages.N0 S))
    (μ : Fin 4) (b : Bool) (ψ : Scalars) : Scalars :=
  let e : Fine := if b then unit _ μ else -(unit _ μ : Fine)
  fun x => -Ad (V.val ⟨x, μ, b⟩) (ψ (x + e))

/-- A transported translate in either direction obeys the order minus two Hölder
bound in clause (i). -/
theorem retained_divergence_translate_oriented_holder
    (U : Config N (SequenceAverages.N0 S)) (X : Forms) {α r β : ℝ}
    (hU : ∀ μ x, (U μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hα : 32 * (S.L : ℝ) * α ≤ 1) (hReg : RegA S.toDomSeq X α)
    (hPlaq : ∀ j, 0 < j → j ≤ S.k → LatticePaths.PlaqBound (expMul 1 X U) (S.toDomSeq.Ω j)
      ((1 / 4 : ℝ) * (a0 S / sp S.L S.k j)^2))
    (hr : 0 < r) (hβ : 0 < β) (hβ₁ : β ≤ 1) (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w) (μ : Fin 4) (b : Bool) (ψ : Scalars) :
    let V := expMul 1 X U
    landauLocalHolderNorm V w β (-2) oneField[retainedDivergenceOrientedTranslate V μ b ψ] ≤
      20 * (S.L : ℝ)^2 * retainedHolderNeighbourConstant S r * landauLocalHolderNorm V w β (-2) oneField[ψ] := by
  intro V
  let E := retainedHolderNeighbourConstant S r
  let M := landauLocalHolderNorm V w β (-2) oneField[ψ]
  let P (y : Bp S) := w y * spacing[y]^2
  let D (y : Bp S) := E * M / P y
  let center (z : Fine) : Bp S := ⟨bc S.toDomSeq z, bc_mem_detB S z⟩
  let e : Fine := if b then unit _ μ else -(unit _ μ : Fine)
  let φ := retainedDivergenceOrientedTranslate V μ b ψ
  have hL₃ : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hL₁ : (1 : ℝ) ≤ S.L := by linarith
  have hTr := vectorBlockTransports_expMul (by nlinarith only [hRM, hL₃] : 3 * (S.L : ℝ) ≤ RM) X U hU hα hReg
  have hP (y : Bp S) : 0 < P y := mul_pos (hw.1 y) (pow_pos (mul_pos (a0_pos S) (aB_pos S y)) _)
  have hM : 0 ≤ M := retained_divergence_local_nonneg V w hw.1 β (-2) oneField[ψ]
  have hE : 0 ≤ E := by dsimp only [E, retainedHolderNeighbourConstant]; positivity
  have hD (y : Bp S) : 0 ≤ D y := div_nonneg (mul_nonneg hE hM) (hP y).le
  choose A H hA hH hAH hValue hMod using fun y => local_box_envelopes V w hw.1 β (-2) oneField[ψ] y
  have hLocal (y : Bp S) : P y * (A y + H y) ≤ M := by
    have hSp := mul_pos (a0_pos S) (aB_pos S y)
    have h := mul_le_mul_of_nonneg_left (hAH y) (pow_nonneg hSp.le 2)
    rw [Real.rpow_neg hSp.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    rw [← mul_assoc _ _ (landauLocalHolderNorm V w β (-(2 : ℕ)) oneField[ψ]),
      mul_inv_cancel₀ (pow_ne_zero 2 hSp.ne'), one_mul] at h
    simpa only [P, M, Nat.cast_ofNat, mul_left_comm (w y), mul_assoc] using h
  have hE' : (S.L : ℝ)^2 * Real.exp ((r / 8) * (8 * S.L + 2)) ≤ E := by
    have hPow : (S.L : ℝ)^2 ≤ (S.L : ℝ)^4 := pow_le_pow_right₀ hL₁ (by decide)
    have hQuad : (S.L : ℝ) + 1 / 4 ≤ (S.L : ℝ)^4 := by
      nlinarith only [hPow, hL₃, sq_nonneg ((S.L : ℝ) - 2)]
    refine mul_le_mul (pow_le_pow_right₀ hL₁ (by decide)) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hQuad hr.le]
  have hCompare (y : Bp S) (z : Fine) (hz : Blocks.dinf z y.1 < 2 * S.L ^ S.toDomSeq.sc y.1) :
      A (center z) + H (center z) ≤ D y ∧ aB S y ≤ S.L * aB S (center z) := by
    have hz' : (Blocks.dinf z y.1 : ℝ) < 2 * aB S y := by unfold aB; exact_mod_cast hz
    obtain ⟨hWeight, hSpacing⟩ := landau_enlarged_block_weight_spacing (by positivity : 0 ≤ r / 8) hRM w hw y z hz'
    have hSp : vectorBlockSpacing S z = spacing[center z] := by
      unfold vectorBlockSpacing aB
      rw [sc_bc]
    rw [hSp] at hSpacing
    change w y ≤ Real.exp ((r / 8) * (8 * S.L + 2)) * w (center z) at hWeight
    have hW : P y ≤ E * P (center z) := by
      calc
        _ ≤ (Real.exp ((r / 8) * (8 * S.L + 2)) * w (center z)) * ((S.L : ℝ) * spacing[center z])^2 :=
          mul_le_mul hWeight (pow_le_pow_left₀ (mul_nonneg (a0_pos S).le (aB_pos S y).le) hSpacing 2)
            (pow_nonneg (mul_nonneg (a0_pos S).le (aB_pos S y).le) 2)
            (mul_nonneg (Real.exp_pos _).le (hw.1 _).le)
        _ = ((S.L : ℝ)^2 * Real.exp ((r / 8) * (8 * S.L + 2))) * P (center z) := by dsimp only [P]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hE' (hP _).le
    refine ⟨(le_div_iff₀ (hP y)).2 ?_, ?_⟩
    · have hh := mul_le_mul_of_nonneg_right hW (add_nonneg (hA (center z)) (hH (center z)))
      calc
        _ = P y * (A (center z) + H (center z)) := by ring
        _ ≤ (E * P (center z)) * (A (center z) + H (center z)) := hh
        _ = E * (P (center z) * (A (center z) + H (center z))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hLocal _) hE
    · rw [← mul_left_comm] at hSpacing
      exact le_of_mul_le_mul_left hSpacing (a0_pos S)
  have hHalf (z : Fine) : Blocks.dinf z (center z).1 ≤ Blocks.half S.L (S.toDomSeq.sc (center z).1) :=
    dinf_le_half S (mem_blk_bc S z)
  have hRange (z : Fine) : Blocks.dinf z (center z).1 < S.L ^ S.toDomSeq.sc (center z).1 := by
    have hh := hHalf z
    unfold Blocks.half at hh
    have hp := pow_pos S.Lpos (S.toDomSeq.sc (center z).1)
    omega
  have hShift (y : Bp S) (x : Fine) (hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1) :
      Blocks.dinf (x + e) y.1 < 2 * S.L ^ S.toDomSeq.sc y.1 := by
    have hp := pow_pos S.Lpos (S.toDomSeq.sc y.1)
    have hh : Blocks.dinf (x + e) y.1 ≤ Blocks.dinf x y.1 + 1 := by
      cases b with
      | true => exact retained_dinf_translate_unit_le x y.1 μ
      | false =>
        have hh : Blocks.dinf (x + e) x ≤ 1 := by simpa only [e, Bool.false_eq_true,
          ite_false, sub_eq_add_neg] using dinf_sub_unit x μ
        exact (Blocks.dinf_triangle (x + e) x y.1).trans (by omega)
    omega
  have hψ (y : Bp S) (z : Fine) (hz : Blocks.dinf z y.1 < 2 * S.L ^ S.toDomSeq.sc y.1) : ‖ψ z‖ ≤ D y :=
    (hValue (center z) () z (hRange z)).trans ((le_add_of_nonneg_right (hH _)).trans (hCompare y z hz).1)
  have hLink (y : Bp S) (x : Fine) (hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1) (Z : Mat) :
      ‖Ad (V.val ⟨x, μ, b⟩) Z‖ ≤ 2 * ‖Z‖ := by
    have hp := pow_pos S.Lpos (S.toDomSeq.sc y.1)
    have h := hTr y x [(⟨x, μ, b⟩ : Bond (SequenceAverages.N0 S))] (Or.inl hx)
      (by simp [IsPath]) (by simpa using (Nat.succ_le_of_lt hp)) Z
    simpa only [LatticePaths.hol_cons, LatticePaths.hol_nil, mul_one] using h
  have hφ (y : Bp S) (x : Fine) (hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1) : ‖φ x‖ ≤ 2 * D y := by
    change ‖-Ad (V.val ⟨x, μ, b⟩) (ψ (x + e))‖ ≤ _
    rw [norm_neg]
    exact (hLink y x hx _).trans (mul_le_mul_of_nonneg_left (hψ y _ (hShift y x hx)) (by norm_num))
  refine retained_local_holder_norm_le V w (fun y => (hw.1 y).le) β (-2) oneField[φ]
    (fun y => 2 * D y) (fun y => 18 * (S.L : ℝ)^2 * D y) _
    (fun y => by have := hD y; positivity) (fun y => by have := hD y; positivity) (fun y _ x => hφ y x) ?_ ?_
  · intro y _ x x' γ hx hx' hxx hlen hγ
    let l := Blocks.d1 x x'
    let radius := S.L ^ S.toDomSeq.sc y.1
    let t : ℝ := l / aB S y
    have hR : aB S y = (radius : ℝ) := by simp only [aB, radius, Nat.cast_pow]
    have hℓ : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    have ht₀ : 0 ≤ t := div_nonneg hℓ (aB_pos S y).le
    have ht₁ : t ≤ 1 := (div_le_one (aB_pos S y)).2 (by rw [hR]; exact_mod_cast hlen)
    have htβ : t ≤ t^β := LocalLaplacian.rpow_ge_self ht₀ ht₁ hβ hβ₁
    have hPow : 0 ≤ t^β := Real.rpow_nonneg ht₀ _
    have hγLen : γ.length ≤ radius := by rw [hγ.2.2]; exact hlen
    by_cases hSmall : 2 * l * S.L ≤ radius
    · let z := x + e
      let z' := x' + e
      let q := center z
      have hQ := hCompare y z (hShift y x hx)
      have hq : Blocks.dinf z q.1 < S.L ^ S.toDomSeq.sc q.1 := hRange z
      have hqRadius : 2 * l ≤ S.L ^ S.toDomSeq.sc q.1 := by
        have hh : (radius : ℝ) ≤ S.L * (S.L : ℝ)^S.toDomSeq.sc q.1 := by
          rw [← hR]
          exact hQ.2
        have hh' : radius ≤ S.L * (S.L ^ S.toDomSeq.sc q.1) := by exact_mod_cast hh
        have hc : 2 * l * S.L ≤ (S.L ^ S.toDomSeq.sc q.1) * S.L := by rw [mul_comm (S.L ^ _)]; exact hSmall.trans hh'
        exact Nat.le_of_mul_le_mul_right hc S.Lpos
      have hzDist : Blocks.d1 z z' = l := d1_add_add x x' e
      have hq' : Blocks.dinf z' q.1 < S.L ^ S.toDomSeq.sc q.1 := by
        have hd := Blocks.dinf_triangle z' z q.1
        have hi := Blocks.dinf_le_d1 z z'
        rw [hzDist, Blocks.dinf_comm] at hi
        have hFloor := hHalf z
        change Blocks.dinf z q.1 ≤ Blocks.half S.L (S.toDomSeq.sc q.1) at hFloor
        unfold Blocks.half at hFloor
        have hp := pow_pos S.Lpos (S.toDomSeq.sc q.1)
        omega
      have hzNe : z ≠ z' := fun h => hxx (add_right_cancel h)
      have hzLen : Blocks.d1 z z' ≤ S.L ^ S.toDomSeq.sc q.1 := by omega
      let γ' := γ.map (Bond.shift · e)
      have hzPath : IsShortest z z' γ' := retained_shortest_translate hγ e
      have hrQ : aB S y / aB S q ≤ S.L := (div_le_iff₀ (aB_pos S q)).2 hQ.2
      have hrQ₀ : 0 ≤ aB S y / aB S q := div_nonneg (aB_pos S y).le (aB_pos S q).le
      have hRatio : ((Blocks.d1 z z' : ℝ) / aB S q)^β ≤ (S.L : ℝ) * t^β := by
        rw [hzDist, show (l : ℝ) / aB S q = t * (aB S y / aB S q) by dsimp only [t]; field_simp [(aB_pos S y).ne']]
        rw [Real.mul_rpow ht₀ hrQ₀]
        calc
          _ ≤ t^β * (S.L : ℝ)^β := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hrQ₀ hrQ hβ.le) hPow
          _ ≤ t^β * (S.L : ℝ) := by
            have ht := Real.rpow_le_rpow_of_exponent_le hL₁ hβ₁
            rw [Real.rpow_one] at ht
            exact mul_le_mul_of_nonneg_left ht hPow
          _ = _ := by ring
      have hModQ : ‖Ad (V.hol γ') (ψ z') - ψ z‖ ≤ ((S.L : ℝ) * t^β) * D y := by
        exact (hMod q () z z' γ' hq hq' hzNe hzLen hzPath).trans
          (mul_le_mul hRatio ((le_add_of_nonneg_left (hA _)).trans hQ.1) (hH _) (by positivity))
      have hLen₀ : 1 ≤ γ.length := by rw [hγ.2.2]; exact d1_pos hxx
      have hLen : 2 * γ.length * S.L ≤ radius := by rwa [hγ.2.2]
      have hLadder := retained_divergence_short_ladder_oriented U X hU hα hReg hPlaq
        (by nlinarith only [hRM, hL₃]) y hγ hx hx' hLen₀ hLen μ b (ψ z')
      rw [hγ.2.2] at hLadder
      change ‖Ad (V.val ⟨x, μ, b⟩ * V.hol γ') (ψ z') - Ad (V.hol γ * V.val ⟨x', μ, b⟩) (ψ z')‖ ≤ 4 * (S.L : ℝ)^2 * t * ‖ψ z'‖ at hLadder
      let B := Ad (V.hol γ * V.val ⟨x', μ, b⟩) (ψ z')
      let C := Ad (V.val ⟨x, μ, b⟩ * V.hol γ') (ψ z')
      have hSplit : Ad (V.hol γ) (φ x') - φ x = (C - B) - Ad (V.val ⟨x, μ, b⟩) (Ad (V.hol γ') (ψ z') - ψ z) := by
        simp only [φ, retainedDivergenceOrientedTranslate, Ad_neg, Ad_sub, C, B, Ad_mul, z, z', e]
        abel
      change ‖Ad (V.hol γ) (φ x') - φ x‖ ≤ _
      rw [hSplit]
      calc
        _ ≤ ‖C - B‖ + ‖Ad (V.val ⟨x, μ, b⟩) (Ad (V.hol γ') (ψ z') - ψ z)‖ := norm_sub_le _ _
        _ ≤ 4 * (S.L : ℝ)^2 * t * ‖ψ z'‖ + 2 * ‖Ad (V.hol γ') (ψ z') - ψ z‖ :=
          add_le_add hLadder (hLink y x hx _)
        _ ≤ 4 * (S.L : ℝ)^2 * t^β * D y + 2 * ((S.L : ℝ) * t^β * D y) := by
          have hZ := hψ y z' (hShift y x' hx')
          gcongr
        _ ≤ t^β * (18 * (S.L : ℝ)^2 * D y) := by
          have hC : 4 * (S.L : ℝ)^2 + 2 * S.L ≤ 18 * (S.L : ℝ)^2 := by
            nlinarith only [sq_nonneg ((S.L : ℝ) - 1), hL₃]
          nlinarith only [mul_le_mul_of_nonneg_left hC (mul_nonneg hPow (hD y))]
    · have htLarge : 1 ≤ 2 * (S.L : ℝ) * t := by
        have hN : radius ≤ 2 * l * S.L := by omega
        have hR' : aB S y ≤ 2 * (l : ℝ) * S.L := by rw [hR]; exact_mod_cast hN
        rw [show 2 * (S.L : ℝ) * t = (2 * (l : ℝ) * S.L) / aB S y by dsimp only [t]; ring]
        exact (le_div_iff₀ (aB_pos S y)).2 (by simpa using hR')
      have hTL := (hTr y x γ (Or.inl hx) hγ.1 hγLen (φ x')).trans
        (mul_le_mul_of_nonneg_left (hφ y x' hx') (by norm_num))
      have hS : (6 : ℝ) ≤ 18 * (S.L : ℝ)^2 * t^β := by
        have h₀ := htLarge.trans (mul_le_mul_of_nonneg_left htβ (by positivity : 0 ≤ 2 * (S.L : ℝ)))
        have h₁ : 6 * (2 * (S.L : ℝ)) ≤ 18 * (S.L : ℝ)^2 := by
          nlinarith only [hL₃, sq_nonneg ((S.L : ℝ) - 1)]
        nlinarith only [h₀, mul_le_mul_of_nonneg_right h₁ hPow]
      calc
        _ ≤ ‖Ad (V.hol γ) (φ x')‖ + ‖φ x‖ := norm_sub_le _ _
        _ ≤ 2 * (2 * D y) + 2 * D y := add_le_add hTL (hφ y x hx)
        _ = 6 * D y := by ring
        _ ≤ t^β * (18 * (S.L : ℝ)^2 * D y) := by
          nlinarith only [mul_le_mul_of_nonneg_right hS (hD y)]
  · intro y
    rw [show (-(-2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    change P y * (2 * D y + 18 * (S.L : ℝ)^2 * D y) ≤ 20 * (S.L : ℝ)^2 * E * M
    have hC : 2 + 18 * (S.L : ℝ)^2 ≤ 20 * (S.L : ℝ)^2 := by
      nlinarith only [hL₃, sq_nonneg ((S.L : ℝ) - 1)]
    have hPD : P y * D y = E * M := by dsimp only [D]; field_simp [(hP y).ne']
    calc
      _ = (2 + 18 * (S.L : ℝ)^2) * (P y * D y) := by ring
      _ = (2 + 18 * (S.L : ℝ)^2) * (E * M) := by rw [hPD]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hC (mul_nonneg hE hM)]

/-- The transported forward translate obeys the order minus two Hölder
bound in clause (i). -/
theorem retained_divergence_translate_holder
    (U : Config N (SequenceAverages.N0 S)) (X : Forms) {α r β : ℝ}
    (hU : ∀ μ x, (U μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hα : 32 * (S.L : ℝ) * α ≤ 1) (hReg : RegA S.toDomSeq X α)
    (hPlaq : ∀ j, 0 < j → j ≤ S.k → LatticePaths.PlaqBound (expMul 1 X U) (S.toDomSeq.Ω j)
      ((1 / 4 : ℝ) * (a0 S / sp S.L S.k j)^2))
    (hr : 0 < r) (hβ : 0 < β) (hβ₁ : β ≤ 1) (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w) (μ : Fin 4) (ψ : Scalars) :
    let V := expMul 1 X U
    landauLocalHolderNorm V w β (-2) oneField[retainedDivergenceTranslate V μ ψ] ≤
      20 * (S.L : ℝ)^2 * retainedHolderNeighbourConstant S r * landauLocalHolderNorm V w β (-2) oneField[ψ] := by
  intro V
  have hEq : retainedDivergenceOrientedTranslate V μ true ψ = retainedDivergenceTranslate V μ ψ := rfl
  have h := retained_divergence_translate_oriented_holder U X hU hα hReg hPlaq hr hβ hβ₁ hRM w hw μ true ψ
  change landauLocalHolderNorm V w β (-2) oneField[retainedDivergenceOrientedTranslate V μ true ψ] ≤ _
    at h
  rwa [hEq] at h

/-- All four conclusions of the retained sources-in-divergence-form lemma. -/
theorem retained_divergence_sources : RetainedDivergenceSourcesTheorem (N := N) (S := S) := by
  intro G hG ΩD U X α β r B₀ Bβ B'₀ B'β _hWide hR hmM hU hα hReg V hV hPlaq hProp hr hβ hβ'
    hB₀ hBβ hB'₀ hSep hSum hRM w hw
  have hL₃ : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hR' : 21 * (S.L : ℝ) ≤ S.R := by exact_mod_cast hR
  have hR₈ : (8 : ℝ) ≤ S.R := by linarith
  have hPow : (S.L : ℝ)^2 ≤ (S.L : ℝ)^S.mM := pow_le_pow_right₀ (by linarith) hmM
  have hRM₈ : 8 * (S.L : ℝ)^2 ≤ RM := by
    push_cast
    exact mul_le_mul hR₈ hPow (by positivity) (Nat.cast_nonneg _)
  have hTrans := vectorBlockTransports_expMul (by nlinarith only [hRM, hL₃] : 3 * (S.L : ℝ) ≤ RM) X U hU hα hReg
  have hGlobal := (retained_global_bounds hG hProp hr hB₀ hSep hSum).1
  have hHolder := retained_global_holder hG U X hU hα hReg hProp hr hβ hβ' hβ hβ'.le
    hB₀ hBβ hB'₀ hSep hSum hRM
  have hBg : 0 ≤ retainedGlobalBoundConstant S r B₀ := by
    unfold retainedGlobalBoundConstant Summation.ContSeq.c1
    positivity
  exact ⟨fun μ ψ => ⟨retained_divergence_translate_identity V μ ψ,
      retained_divergence_translate_holder U X hU hα hReg hPlaq hr hβ hβ'.le hRM₈ w hw μ ψ⟩,
    retained_divergence_sources_vector hG U X hU hα hReg hProp hr hβ hβ'.le hB₀ hB'₀ hSep hSum hRM w hw,
    retained_divergence_sources_scalar hG hGlobal hHolder hBg w hw,
    retained_divergence_sources_gauge hG hProp hr hB₀ hBβ hSep hSum hRM₈ w hw hTrans hV⟩

end

end CoreLean.WalkLocal
