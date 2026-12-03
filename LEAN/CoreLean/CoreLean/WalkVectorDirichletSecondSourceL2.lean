import CoreLean.WalkVectorDirichletGreenSecondL2
import CoreLean.SFL2DualGB

/-! Transpose of an order-zero vector Green block row. -/

namespace CoreLean
namespace WalkLocal

open Matrix Lattices SeqDom SFBounds SmallFieldBlocks VecUnits ConcretePairing
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y

private noncomputable def tracePair (f g : Forms) : ℂ :=
  ∑ z : Fin 4 × Fine, ntr (f z.1 z.2 * g z.1 z.2)

private theorem tracePair_le (f g : Forms) : ‖tracePair f g‖ ≤ n2 f * n2 g := by
  unfold tracePair
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun z _ => norm_ntr_mul_le _ _).trans ?_)
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin 4 × Fine))
    (fun z => hs (f z.1 z.2)) (fun z => hs (g z.1 z.2))
  simpa only [n2, hs_sq] using h

private theorem tracePair_restr_left (Y : Set Fine) (f g : Forms)
    (hf : SuppIn Y f) : tracePair f g = tracePair f (restr Y g) := by
  unfold tracePair
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : z.2 ∈ Y
  · simp [restr, hz]
  · simp [hf _ _ hz, restr, hz]

private theorem tracePair_restr_right (Y : Set Fine) (f g : Forms)
    (hg : SuppIn Y g) : tracePair f g = tracePair (restr Y f) g := by
  unfold tracePair
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : z.2 ∈ Y
  · simp [restr, hz]
  · simp [hg _ _ hz, restr, hz]

set_option maxHeartbeats 2600000 in
/-- A Hilbert–Schmidt bound on one off-diagonal block gives the same bound
on the corresponding transposed block. The trace pairing can be bilinear,
since the dual vector is the conjugate transpose of the retained output. -/
private theorem vector_block_l2_of_trace_adjoint (Q Qt : Op) (Y Z : Set Fine) {M : ℝ} (hM : 0 ≤ M)
    (hAdj : ∀ f g, tracePair f (Q g) = tracePair (Qt f) g)
    (hQt : ∀ f : Forms, SuppIn Y f → n2 (restr Z (Qt f)) ≤ M * n2 f)
    (J : Forms) (hJ : SuppIn Z J) : n2 (restr Y (Q J)) ≤ M * n2 J := by
  let v := restr Y (Q J)
  let w : Forms := fun i x => (v i x)ᴴ
  have hw : SuppIn Y w := by
    intro i x hx
    simp [w, v, restr, hx]
  have hn : n2 w = n2 v := by simp only [n2, w, hs2_conjTranspose]
  have hd : (tracePair w v).re = (n2 v) ^ 2 := by
    unfold tracePair n2
    rw [Complex.re_sum, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => hs2_nonneg _)]
    rfl
  have he : tracePair w v = tracePair (restr Z (Qt w)) J := by
    rw [← tracePair_restr_left Y w (Q J) hw, hAdj, tracePair_restr_right Z (Qt w) J hJ]
  have hb : (n2 v) ^ 2 ≤ (M * n2 J) * n2 v := by
    rw [← hd, he]
    calc
      _ ≤ ‖tracePair (restr Z (Qt w)) J‖ := Complex.re_le_norm _
      _ ≤ n2 (restr Z (Qt w)) * n2 J := tracePair_le _ _
      _ ≤ (M * n2 w) * n2 J := mul_le_mul_of_nonneg_right (hQt w hw) (n2_nonneg _)
      _ = (M * n2 J) * n2 v := by rw [hn]; ring
  change n2 v ≤ M * n2 J
  rcases (n2_nonneg v).eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg hM (n2_nonneg _)
  · exact le_of_mul_le_mul_right (by rwa [← pow_two]) h

omit [NeZero N] in
private theorem pairForm1_tracePair (a : ℂ) (f g : Forms) :
    pairForm1 a f g = a ^ 4 * tracePair f g := by
  unfold tracePair
  rw [Fintype.sum_prod_type]
  simp only [pairForm1_apply', wpair_apply, Finset.mul_sum]

private theorem pairForm1_signed_second (a : ℂ) (U : Config N (SequenceAverages.N0 S))
    (b c : Bool) (κ ν : Fin 4) (f g : Forms) :
    pairForm1 a f (vectorSignedDiff b a U κ (vectorSignedDiff c a U ν g)) =
      pairForm1 a (vectorSignedDiff (!c) a U ν (vectorSignedDiff (!b) a U κ f)) g := by
  have hForm (b : Bool) (κ : Fin 4) (f : Forms) :
      vectorSignedDiff b a U κ f = fun i => signedDiff b a U κ (f i) :=
    funext fun i => funext fun x => vectorSignedDiff_apply b a U κ f i x
  simp only [hForm]
  cases b <;> cases c <;> simp only [signedDiff, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_true, ite_false]
  · exact pairForm1_DbwDbw S a U κ ν f g
  · exact pairForm1_adj_bf S a U κ ν f g
  · exact pairForm1_adj_fb S a U κ ν f g
  · exact pairForm1_adj_ff S a U κ ν f g

/-- Move two output differences of a symmetric vector operator to the source
by adjunction, reversing the order and switching the sign of each stencil. -/
theorem vector_second_source_l2_of_symmetric (G₀ : Op)
    (U : Config N (SequenceAverages.N0 S)) (a : ℂ) (ha : a ≠ 0) (b c : Bool)
    (κ ν : Fin 4) (y p : Bp S) {M : ℝ} (hM : 0 ≤ M)
    (hSymm : ∀ f g : Forms, pairForm1 a (G₀ f) g = pairForm1 a f (G₀ g))
    (hOutput : ∀ f : Forms, SuppIn (↑(block(y.1)) : Set Fine) f →
      n2 (restr (↑(block(p.1)) : Set Fine)
        (vectorSignedDiff (!c) a U ν (vectorSignedDiff (!b) a U κ (G₀ f)))) ≤ M * n2 f)
    (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J) :
    n2 (restr (↑(block(y.1)) : Set Fine)
      (G₀ (vectorSignedDiff b a U κ (vectorSignedDiff c a U ν J)))) ≤ M * n2 J := by
  let Q := G₀ * vectorSignedDiff b a U κ * vectorSignedDiff c a U ν
  let Qt := vectorSignedDiff (!c) a U ν * vectorSignedDiff (!b) a U κ * G₀
  have hAdj (f g : Forms) : tracePair f (Q g) = tracePair (Qt f) g := by
    refine mul_left_cancel₀ (pow_ne_zero 4 ha) ?_
    rw [← pairForm1_tracePair, ← pairForm1_tracePair]
    change pairForm1 a f (G₀ (vectorSignedDiff b a U κ (vectorSignedDiff c a U ν g))) =
      pairForm1 a (vectorSignedDiff (!c) a U ν (vectorSignedDiff (!b) a U κ (G₀ f))) g
    rw [← hSymm]
    exact pairForm1_signed_second a U b c κ ν (G₀ f) g
  exact vector_block_l2_of_trace_adjoint Q Qt _ _ hM hAdj hOutput J hJ



/-- The first signed source difference is the adjoint of the opposite
output difference of a symmetric vector operator. -/
theorem vector_first_source_l2_of_symmetric (G₀ : Op)
    (U : Config N (SequenceAverages.N0 S)) (a : ℂ) (ha : a ≠ 0) (b : Bool)
    (ν : Fin 4) (y p : Bp S) {M : ℝ} (hM : 0 ≤ M)
    (hSymm : ∀ f g : Forms, pairForm1 a (G₀ f) g = pairForm1 a f (G₀ g))
    (hOutput : ∀ f : Forms, SuppIn (↑(block(y.1)) : Set Fine) f →
      n2 (restr (↑(block(p.1)) : Set Fine) (vectorSignedDiff (!b) a U ν (G₀ f))) ≤ M * n2 f)
    (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J) :
    n2 (restr (↑(block(y.1)) : Set Fine) (G₀ (vectorSignedDiff b a U ν J))) ≤ M * n2 J := by
  let Q := G₀ * vectorSignedDiff b a U ν
  let Qt := vectorSignedDiff (!b) a U ν * G₀
  have hAdj (f g : Forms) : tracePair f (Q g) = tracePair (Qt f) g := by
    refine mul_left_cancel₀ (pow_ne_zero 4 ha) ?_
    rw [← pairForm1_tracePair, ← pairForm1_tracePair]
    change pairForm1 a f (G₀ (vectorSignedDiff b a U ν g)) =
      pairForm1 a (vectorSignedDiff (!b) a U ν (G₀ f)) g
    rw [← hSymm]
    have hForm (b : Bool) (F : Forms) :
        vectorSignedDiff b a U ν F = fun i => signedDiff b a U ν (F i) :=
      funext fun i => funext fun x => vectorSignedDiff_apply b a U ν F i x
    have hw : ∀ f g : Fine → Matrix (Fin N) (Fin N) ℂ,
        wpair (fun _ : Fine => a ^ 4) f g = pair0 a f g := fun f g => by
      simp [wpair_apply, pair0]
    simp only [hForm, pairForm1_apply', hw]
    refine Finset.sum_congr rfl fun μ _ => ?_
    cases b
    · simp only [signedDiff, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
      rw [← pair0_Dfw]
    · simp only [signedDiff, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      exact pair0_Dfw_r S a U ν _ _
  exact vector_block_l2_of_trace_adjoint Q Qt _ _ hM hAdj hOutput J hJ

open WalkBridge PartitionUnity SequenceOperators CompressedInverse SequenceSymmetry PairConcrete CriticalSequence

variable {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

set_option maxHeartbeats 3100000 in
/-- The same-end second source differences of the full compressed vector inverse.
The output estimate is applied to the transpose between the reversed blocks. -/
theorem vector_dirichlet_green_signed_second_source_l2_of_factors
    (U : Config N (SequenceAverages.N0 S)) (hU : ∀ i x, U i x ∈ G.complexified) (hM3 : 3 ≤ S.mM)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤
      MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (b₁ b₂ : Bool) {C₁ C₂ ρ ρ₂ τ C B₂ b δ c γ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hDiff : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hτ : 0 ≤ τ) (hρ₂ : 2 * τ ≤ ρ₂) (hC : 0 ≤ C) (hB₂ : 0 ≤ B₂) (hγ : 0 ≤ γ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hSmall : (48 * (N : ℝ) ^ 2 * b) * c ≤ 1 / 2) (hRate : 2 * τ ≤ δ)
    (hsum : ∀ y : Bp S, ∑ p : Bp S, Real.exp (-(τ * S.dF y.1 p.1)) ≤ c)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let P := vectorCubeGreen hM hR hme heM hD hG U q
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      2 * τ + Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ ρ ∧
      ClippedVectorL2Kernel T U P ρ C ∧
      ClippedVectorGradientL2Kernel T U P (!b₂) ρ
        (SequenceAverages.a0 T ^ 2 * C * Real.exp (4 * ρ) * (3 * T.L * γ)) ∧
      ClippedVectorGradientL2Kernel T U P (!b₁) ρ
        (SequenceAverages.a0 T ^ 2 * C * Real.exp (4 * ρ) * (3 * T.L * γ)) ∧
      ClippedVectorSignedSecondL2Kernel T U P (!b₂) (!b₁) ρ₂ B₂)
    (y p : Bp S) (κ ν : Fin 4) (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J) :
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let V := vectorDirichletFactor hM hR hme heM hD hG U
    let Vt := vectorDirichletFactorT hG hM hR hme heM hD U
    let s := SequenceAverages.a0 S
    let k := 776 * max C₁ 3 * (S.L : ℝ) + 3
    let j := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ) ^ 2
    let K := B₂ + C * Real.exp (4 * ρ) * S.L * (6 * S.L * γ * (k * S.L) + j * (S.L : ℝ) ^ 2)
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (aC_ne S)
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
    UnitG' S hG d → UnitMD S hG d →
    (∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      let dT : Data T N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, C⟩
      UnitG' T hG dT ∧ UnitMD T hG dT ∧
        IsUnit (ckern (piF1 hG C) (vectorCubeOp hM hR hme heM hD hG U q))) →
    (∀ q (p : Bp S) (f : Forms) (m : ℝ), (∀ i x, ‖f i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → f i x = 0) →
      ∀ i x, ‖(P * V q) f i x‖ ≤ b * Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    (∀ q (p : Bp S) (f : Forms) (m : ℝ), P f = f → (∀ i x, ‖f i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → f i x = 0) →
      ∀ i x, ‖(P * Vt q) f i x‖ ≤ b * Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    n2 (restr (↑(block(y.1)) : Set Fine)
      (cinv P Δ (vectorSignedDiff b₁ (s : ℂ) U κ (vectorSignedDiff b₂ (s : ℂ) U ν J)))) ≤
      48 * K * c / (1 - (48 * (N : ℝ) ^ 2 * b) * c) * Real.exp (-(τ * S.dF y.1 p.1)) * n2 J := by
  dsimp only
  intro hGS hMS hCube hV hVt
  let D := S.ef ⁻¹' ΩD
  let P : Op := piF1 hG D
  let a := aC S
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (aC_ne S)
  let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
  let B := 48 * (N : ℝ) ^ 2 * b
  let k := 776 * max C₁ 3 * (S.L : ℝ) + 3
  let j := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ) ^ 2
  let K := B₂ + C * Real.exp (4 * ρ) * S.L * (6 * S.L * γ * (k * S.L) + j * (S.L : ℝ) ^ 2)
  let M := 48 * K * c / (1 - B * c) * Real.exp (-(τ * S.dF y.1 p.1))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hSmall' : B * c < 1 := hSmall.trans_lt (by norm_num)
  have hM₀ : 0 ≤ M := by
    have h := sub_nonneg.mpr hSmall'.le
    dsimp only [M, K, k, j]
    positivity
  have hδ : τ ≤ δ := by linarith only [hτ, hRate]
  have hSum (z : Bp S) : ∑ p : Bp S, Real.exp (-(δ * S.dF z.1 p.1)) ≤ c :=
    (Finset.sum_le_sum fun _ _ => Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hδ (S.dF_nonneg _ _)))).trans (hsum z)
  have hUnit q hq := (hCube q hq).2.2
  obtain ⟨hNorm, hRow⟩ := vector_dirichlet_remainder_contracting_rows hG hM hR hme heM hD
    U hU hM3 hb hc hSmall hSum hGS hMS hCube hV hVt
  have hKG : IsUnit (ckern P Δ) := (vector_series_cubes hM hR hme heM hD hG U
    (by omega) hRM hn (fun q hq => (hKernel q hq).1) hUnit hNorm).1
  have hSymm (f g : Forms) : pairForm1 a (cinv P Δ f) g = pairForm1 a f (cinv P Δ g) :=
    GsD_symm S hG d hGS hMS hKG f g
  refine vector_second_source_l2_of_symmetric (cinv P Δ) U a (aC_ne S) b₁ b₂ κ ν y p
    hM₀ hSymm ?_ J hJ
  intro f hf
  have hOut := vector_dirichlet_green_signed_second_l2_of_remainder hG hM hR hme heM hD U hM3
    hRM hn hUnit (!b₂) (!b₁) hC₁ hC₂ hLip hDiff hτ hρ₂ hC hB₂ hγ hB hc hSmall'
    hRate hsum hKernel p y ν κ f hf hNorm hRow
  rw [S.dF_comm p.1 y.1] at hOut
  exact hOut

end WalkLocal
end CoreLean

