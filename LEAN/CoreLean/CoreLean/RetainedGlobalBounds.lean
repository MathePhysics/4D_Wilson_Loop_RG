import CoreLean.PropagatorsCorScalarProjectionWeighted
import CoreLean.PropagatorsCorVectorPlainWeighted
import CoreLean.RetainedLandauDivergenceScalar
import CoreLean.RetainedLandauDivergenceBounds
import CoreLean.GlobalBoundsDir

/-! Global weighted estimates for the physical Dirichlet propagators. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceAverages SequenceOperators PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "a₀" => a0 S
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" y "]" => (a₀ * aB S y)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1
local notation "scalarInput[" f "]" => (fun _ : Unit => f)

/-- The pointwise formulation of the supremum bound of order `σ`
with the weight at each determining block. -/
def RetainedWeightedValueBound {ι : Type*} (w : Bp S → ℝ)
    (σ : ℝ) (f : ι → Fine → Mat) (M : ℝ) : Prop :=
  ∀ (y : Bp S) (i : ι) (x : Fine), x ∈ block[y] →
    w y * ‖f i x‖ ≤ spacing[y] ^ σ * M

/-- The common weighted constant for the interior and boundary estimates. -/
def retainedGlobalBoundConstant (S : SeqDom) (r B₀ : ℝ) : ℝ :=
  (1 + 2 * Real.exp r) * ((S.L : ℝ)^4 * B₀ * S.toContSeq.c1 (1 / 2) (r / 2))

/-- Weighted estimates for the retained scalar and vector Green operators
and the scalar projection. The source arrays in the divergence estimates
may have nonzero values outside the fine Dirichlet domain. -/
structure RetainedGlobalGreenClaims {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (r B : ℝ) : Prop where
  scalar :
    ∀ (w : Bp S → ℝ), landauWeightOfRate (r / 8) w → ∀ σ : ℝ, |σ| ≤ 4 →
      ∀ (f : Scalars) (M : ℝ), 0 ≤ M → (∀ x, f x ∈ G.lieC) →
      RetainedWeightedValueBound w σ scalarInput[f] M →
      let D := S.ef ⁻¹' ΩD
      let G' := Gp S hG (fun _ => True) logM V 1 D
      let P := PsD S hG (fun _ => True) logM V 1 D
      RetainedWeightedValueBound w (σ + 2) scalarInput[G' f] (B * M) ∧
      RetainedWeightedValueBound w (σ + 1) (D0L (a₀ : ℂ) V (G' f)) (B * M) ∧
      RetainedWeightedValueBound w σ scalarInput[Lap (a₀ : ℂ) V (G' f)] (B * M) ∧
      RetainedWeightedValueBound w σ scalarInput[P f] (B * M) ∧
      RetainedWeightedValueBound w (σ - 1) (D0L (a₀ : ℂ) V (P f)) (B * M)
  scalarDivergence :
    ∀ (w : Bp S → ℝ), landauWeightOfRate (r / 8) w → ∀ σ : ℝ, |σ| ≤ 4 →
      ∀ (f : Fin 4 → Scalars) (M : ℝ), 0 ≤ M → (∀ i x, f i x ∈ G.lieC) →
      RetainedWeightedValueBound w σ f M →
      let G' := Gp S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
      RetainedWeightedValueBound w (σ + 1) scalarInput[G' (Ds1L (a₀ : ℂ) V f)] (B * M)
  vector :
    ∀ (w : Bp S → ℝ), landauWeightOfRate (r / 8) w → ∀ σ : ℝ, |σ| ≤ 4 →
      ∀ (f : Forms) (M : ℝ), 0 ≤ M → RetainedWeightedValueBound w σ f M →
      let Gs := GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
      RetainedWeightedValueBound w (σ + 2) (Gs f) (B * M) ∧
      ∀ κ, RetainedWeightedValueBound w (σ + 1) (vectorSignedDiff true (a₀ : ℂ) V κ (Gs f)) (B * M)
  vectorDivergence :
    ∀ (w : Bp S → ℝ), landauWeightOfRate (r / 8) w → ∀ σ : ℝ, |σ| ≤ 4 →
      ∀ (f : Fin 4 → Forms) (M : ℝ), 0 ≤ M →
      RetainedWeightedValueBound w σ (fun i : Fin 4 × Fin 4 => f i.1 i.2) M →
      let Gs := GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
      RetainedWeightedValueBound w (σ + 1) (Gs (physicalVectorDivergence false (a₀ : ℂ) V f)) (B * M)

/-- The backward difference correction on both the retained sites and
the starts of retained bonds, with the manuscript boundary coefficient. -/
def RetainedGlobalBoundaryClaims (D : Set Fine) (V : Config N (SequenceAverages.N0 S)) (r : ℝ) : Prop :=
  ∀ (w : Bp S → ℝ), landauWeightOfRate (r / 8) w → ∀ σ : ℝ, -3 ≤ σ → σ ≤ 4 →
    ∀ (f : Scalars) (M : ℝ), 0 ≤ M → RetainedWeightedValueBound w σ scalarInput[f] M →
    ∀ (Q : Set Fine), (Q = D ∨ ∃ i : Fin 4, Q = {x | x ∈ D ∧ x + unit _ i ∈ D}) →
    ∀ (j : Fin 4) (y : Bp S) (x : Fine), x ∈ Q → x ∈ block[y] →
      let b := GlobalBounds.bDir (a₀ : ℂ) V j Q f
      Dbw (a₀ : ℂ) V j f x = Dbw (a₀ : ℂ) V j (Q.indicator f) x + b x ∧
      w y * ‖b x‖ ≤ spacing[y] ^ (σ - 1) * (2 * Real.exp r * M)

/-- The global bounds of the concrete propagators with the two
separation thresholds of the manuscript. -/
def RetainedGlobalBoundsTheorem : Prop :=
  ∀ {G : GaugeGroup N} (hG : G.LieInput) {ΩD : Set (Tor (ellT S.L S.mT))}
    {U V : Config N (SequenceAverages.N0 S)} {r β₀ ε B₀ Bβ B'₀ B'β : ℝ},
    PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β →
    0 < r → 0 ≤ B₀ → 32 * Real.log S.L / r ≤ RM → S.toContSeq.r1 (1 / 2) (r / 2) ≤ RM →
    RetainedGlobalGreenClaims hG ΩD V r (retainedGlobalBoundConstant S r B₀) ∧
    (WideDom S (S.ef ⁻¹' ΩD) →
      (∀ (j : Fin 4) (x : Fine) (Z : Mat), ‖Ad (V.val ⟨x, j, false⟩) Z‖ ≤ 2 * ‖Z‖) →
      RetainedGlobalBoundaryClaims (S.ef ⁻¹' ΩD) V r)

/-- The common shell sum after allowing for the weight and the spacing ratio. -/
theorem retained_global_row_sum {r : ℝ} (hr : 0 < r)
    (hSum : S.toContSeq.r1 (1 / 2) (r / 2) ≤ RM)
    {δ : ℝ} (hδ : r / 2 ≤ δ) (y : Bp S) :
    (∑ p : Bp S, Real.exp (-((δ - 2 * (r / 8)) * dB S y p))) ≤
      S.toContSeq.c1 (1 / 2) (r / 2) := by
  have h := S.summation_fine (α := 1 / 2) (δ := r / 2) (by norm_num) (by positivity) hSum y.2
  calc
    _ ≤ ∑ p : Bp S, Real.exp (-((1 / 2 * (r / 2)) * dB S y p)) := by
      refine Finset.sum_le_sum fun p _ => Real.exp_le_exp.2 ?_
      nlinarith only [hδ, dB_nonneg S y p]
    _ ≤ _ := by
      change (∑ p : Bp S, Real.exp (-((1 / 2 * (r / 2)) * S.dF y.1 p.1))) ≤ _
      rw [Finset.sum_coe_sort (detB S.toDomSeq) (fun z => Real.exp (-((1 / 2 * (r / 2)) * S.dF y.1 z)))]
      exact h

set_option maxHeartbeats 2200000 in
-- Sum the physical projection derivative after canceling the source-block volume.
/-- The projection gradient loses one order in an arbitrary weight,
with the shell sum taken at the projection decay minus twice the weight rate. -/
theorem retained_projection_gradient_in_weight {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)}
    {r ρ B₀ σ c M : ℝ} (hP : RetainedProjectionKernelClaims hG V ΩD r B₀)
    (w : Bp S → ℝ) (hw : landauWeightOfRate ρ w)
    (hScale : 4 * Real.log S.L ≤ ρ * RM) (hσ : |σ| ≤ 4)
    (hB₀ : 0 ≤ B₀) (hM : 0 ≤ M) (y : Bp S) (x : Fine) (hx : x ∈ block[y]) (κ : Fin 4)
    (hSum : (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ρ) * dB S y p))) ≤ c)
    (f : Scalars) (hf : ∀ z, f z ∈ G.lieC)
    (hfW : ∀ p z, z ∈ block[p] → w p * ‖f z‖ ≤ spacing[p]^σ * M) :
    let P := PsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
    w y * ‖D0L (a₀ : ℂ) V (P f) κ x‖ ≤
      (S.L : ℝ) ^ (4 : ℝ) * B₀ * c * spacing[y] ^ (σ - 1) * M := by
  intro P
  let T : Module.End ℂ Scalars := LinearMap.proj κ ∘ₗ D0L (a₀ : ℂ) V ∘ₗ P
  rw [sub_eq_add_neg]
  refine retained_landau_scalar_of_blocks hG (T ∘ₗ LinearMap.proj ()) w hw hScale hσ
    hB₀ hM y x (q := -1) hSum ?_ (fun (_ : Unit) => f) (fun _ => hf) (fun p _ => hfW p)
  intro p F A hA hF hSupp hNorm
  rw [Real.rpow_neg_one]
  have hC : 0 ≤ B₀ * spacing[y]⁻¹ * Real.exp (-((r / 2) * dB S y p)) :=
    mul_nonneg (mul_nonneg hB₀ (inv_nonneg.mpr (mul_pos (a0_pos S) (aB_pos S y)).le))
      (Real.exp_pos _).le
  refine scalar_block_row_of_physical_entries (G := G) T p x hC hA ?_
    (F ()) (hF ()) (hSupp ()) (hNorm ())
  intro z hz Z hZ
  have h := (hP.2 y p Z hZ (fun _ => 0)
    (fun _ => (GaugeGroup.lieCSubmodule hG).zero_mem) x hx z hz).2.1
  have hκ := (norm_le_pi_norm _ κ).trans h
  change ‖((a₀ ^ (-4 : ℤ) : ℝ) : ℂ) • T (Pi.single z Z) x‖ ≤ _ at hκ
  exact hκ.trans_eq (by simp only [zpow_neg_one]; ring)

set_option maxHeartbeats 2600000 in
-- Elaborate the vector response after currying the source components by direction.
/-- The weighted vector divergence response for either source difference. -/
theorem retained_global_vector_divergence_bounds {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r β₀ ε B₀ Bβ B'₀ B'β : ℝ}
    (hBounds : VectorPhysicalPropagatorClaims hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hr : 0 < r) (hB₀ : 0 ≤ B₀) (hSep : 32 * Real.log S.L / r ≤ RM)
    (hSum : S.toContSeq.r1 (1 / 2) (r / 2) ≤ RM) (d : Bool) :
    ∀ (w : Bp S → ℝ), landauWeightOfRate (r / 8) w → ∀ σ : ℝ, |σ| ≤ 4 →
      ∀ (f : Fin 4 → Forms) (M : ℝ), 0 ≤ M →
      RetainedWeightedValueBound w σ (fun i : Fin 4 × Fin 4 => f i.1 i.2) M →
      let Gs := GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
      RetainedWeightedValueBound w (σ + 1) (Gs (physicalVectorDivergence d (a₀ : ℂ) V f))
        ((S.L : ℝ)^4 * B₀ * S.toContSeq.c1 (1 / 2) (r / 2) * M) := by
  intro w hw σ hσ f M hM hf Gs y i x hx
  let c := S.toContSeq.c1 (1 / 2) (r / 2)
  let B := (S.L : ℝ)^4 * B₀ * c
  have hScale : 4 * Real.log S.L ≤ r / 8 * RM := by
    have h := (div_le_iff₀ hr).1 hSep
    linarith only [h]
  have hSumRow (y : Bp S) := retained_global_row_sum hr hSum (by linarith : r / 2 ≤ r) y
  have hCoeff : (S.L : ℝ) ^ (4 : ℝ) * B₀ * c = B := by
    simp only [B, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
  let curryL : ((Fin 4 × Fin 4) → Scalars) →ₗ[ℂ] (Fin 4 → Forms) :=
    LinearMap.pi fun j => LinearMap.pi fun k => LinearMap.proj (j, k)
  let T : ((Fin 4 × Fin 4) → Scalars) →ₗ[ℂ] Scalars :=
    LinearMap.proj i ∘ₗ Gs ∘ₗ physicalVectorDivergenceL d (a₀ : ℂ) V ∘ₗ curryL
  have h := retained_pointwise_weighted_of_blocks_in_weight (fun _ => True) trivial T y x w
    hw.1 hw.2 hScale hσ (q := 1) (hSumRow y) hB₀ hM ?_
    (fun j : Fin 4 × Fin 4 => f j.1 j.2) (fun _ _ => trivial) hf
  · have hCurry : curryL (fun j : Fin 4 × Fin 4 => f j.1 j.2) = f := by
      funext j κ
      rfl
    change w y * ‖Gs (physicalVectorDivergenceL d (a₀ : ℂ) V
      (curryL (fun j : Fin 4 × Fin 4 => f j.1 j.2))) i x‖ ≤ _ at h
    rw [hCurry, physicalVectorDivergenceL_apply, hCoeff] at h
    exact h.trans_eq (by dsimp only [B, c]; ring)
  intro p F A hA _ hSupp hNorm
  have h := (hBounds.sourcePointwise y p x hx true d i 0 (curryL F) A hA
    (fun j k z => hNorm (j, k) z)).1 (fun j k z hz => hSupp (j, k) z hz)
  simpa only [T, LinearMap.comp_apply, LinearMap.proj_apply, physicalVectorDivergenceL_apply,
    Real.rpow_one, mul_assoc, mul_left_comm, mul_comm] using h

set_option maxHeartbeats 3200000 in
-- All three operators use the same shell sum, with only the projection rate halved.
/-- The scalar and vector pointwise estimates in an arbitrary weight of the
manuscript rate, with the uninflated interior coefficient. -/
theorem retained_global_green_bounds {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r β₀ ε B₀ Bβ B'₀ B'β : ℝ}
    (hBounds : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hr : 0 < r) (hB₀ : 0 ≤ B₀) (hSep : 32 * Real.log S.L / r ≤ RM)
    (hSum : S.toContSeq.r1 (1 / 2) (r / 2) ≤ RM) :
    RetainedGlobalGreenClaims hG ΩD V r ((S.L : ℝ)^4 * B₀ * S.toContSeq.c1 (1 / 2) (r / 2)) := by
  let c := S.toContSeq.c1 (1 / 2) (r / 2)
  let B := (S.L : ℝ)^4 * B₀ * c
  have hScale : 4 * Real.log S.L ≤ r / 8 * RM := by
    have h := (div_le_iff₀ hr).1 hSep
    linarith only [h]
  have hSumRow (y : Bp S) := retained_global_row_sum hr hSum (by linarith : r / 2 ≤ r) y
  have hSumP (y : Bp S) := retained_global_row_sum hr hSum (le_rfl : r / 2 ≤ r / 2) y
  have hCoeff : (S.L : ℝ) ^ (4 : ℝ) * B₀ * c = B := by
    simp only [B, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
  constructor
  · intro w hw σ hσ f M hM hf hfW D G' P
    have hGp (y : Bp S) (x : Fine) (hx : x ∈ block[y]) :=
      retained_landau_scalar_green_weighted hG hBounds.scalar w hw hScale hσ hB₀ hM y x hx
        (hSumRow y) f hf (fun p z hz => hfW p () z hz)
    have hP (y : Bp S) (x : Fine) (hx : x ∈ block[y]) :=
      retained_landau_scalar_projection_weighted hG hBounds.projection w hw hScale hσ hB₀ hM y x hx
        (hSumP y) f hf (fun p z hz => hfW p () z hz)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro y _ x hx
      have h := (hGp y x hx).1
      rw [hCoeff] at h
      exact h.trans_eq (by dsimp only [B, c]; ring)
    · intro y i x hx
      have h := (hGp y x hx).2.1 true i
      rw [hCoeff, physicalScalarDifference_apply] at h
      exact h.trans_eq (by dsimp only [B, c]; ring)
    · intro y _ x hx
      have h := (hGp y x hx).2.2
      rw [hCoeff] at h
      exact h.trans_eq (by dsimp only [B, c]; ring)
    · intro y _ x hx
      have h := hP y x hx
      rw [hCoeff] at h
      exact h.trans_eq (by dsimp only [B, c]; ring)
    · intro y κ x hx
      have h := retained_projection_gradient_in_weight hG hBounds.projection w hw hScale hσ
        hB₀ hM y x hx κ (hSumP y) f hf (fun p z hz => hfW p () z hz)
      rw [hCoeff] at h
      exact h.trans_eq (by dsimp only [B, c]; ring)
  · intro w hw σ hσ f M hM hf hfW G'
    intro y _ x hx
    have h := retained_landau_scalar_of_blocks hG (G' ∘ₗ Ds1L (a₀ : ℂ) V) w hw hScale hσ
      hB₀ hM y x (q := 1) (hSumRow y) ?_ f hf hfW
    · rw [hCoeff] at h
      exact h.trans_eq (by dsimp only [B, c]; ring)
    intro p F A hA hF hSupp hNorm
    have h := (hBounds.scalar.sourcePointwise y p x hx false false 0 F A hA hF hNorm).1 hSupp
    rw [physicalScalarDivergence_backward] at h
    exact h.trans_eq (by rw [Real.rpow_one]; ring)
  · intro w hw σ hσ f M hM hf Gs
    refine ⟨?_, fun κ => ?_⟩
    · intro y i x hx
      let T : Forms →ₗ[ℂ] Scalars := LinearMap.proj i ∘ₗ Gs
      have h := retained_pointwise_weighted_of_blocks_in_weight (fun _ => True) trivial T y x w
        hw.1 hw.2 hScale hσ (q := 2) (hSumRow y) hB₀ hM ?_ f (fun _ _ => trivial) hf
      · rw [hCoeff] at h
        exact h.trans_eq (by dsimp only [B, c]; ring)
      intro p F A hA _ hSupp hNorm
      have h := (hBounds.vector.pointwise y p x hx true i 0 F A hA hNorm hSupp).1
      refine h.trans_eq ?_
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      ring
    · intro y i x hx
      let T : Forms →ₗ[ℂ] Scalars := LinearMap.proj i ∘ₗ vectorSignedDiff true (a₀ : ℂ) V κ ∘ₗ Gs
      have h := retained_pointwise_weighted_of_blocks_in_weight (fun _ => True) trivial T y x w
        hw.1 hw.2 hScale hσ (q := 1) (hSumRow y) hB₀ hM ?_ f (fun _ _ => trivial) hf
      · rw [hCoeff] at h
        exact h.trans_eq (by dsimp only [B, c]; ring)
      intro p F A hA _ hSupp hNorm
      have h := (hBounds.vector.pointwise y p x hx true i κ F A hA hNorm hSupp).2.1
      exact h.trans_eq (by rw [Real.rpow_one]; ring)
  · exact retained_global_vector_divergence_bounds hG hBounds.vector hr hB₀ hSep hSum false

private theorem retained_scale_zero_near_exterior {D : Set Fine} (hD : WideDom S D)
    {x z : Fine} (hz : z ∉ D) (hDist : Blocks.dinf z x ≤ 2) :
    S.toDomSeq.sc x = 0 := by
  by_contra h
  have hm : S.ef x ∈ S.Ω 1 := S.Ω_anti (Nat.pos_of_ne_zero h) (S.ef_mem_sc x)
  exact hz (hD z x hm (hDist.trans (by have := S.three_le_L; omega)))

set_option maxHeartbeats 3600000 in
-- Compare the two scale-zero sites before applying the physical boundary bound.
/-- The backward boundary term has exactly the stated weight coefficient
on retained scalar sites and on the starts of retained vector bonds. -/
theorem retained_global_boundary_bounds {D : Set Fine} (V : Config N (SequenceAverages.N0 S))
    (hWide : WideDom S D) {r : ℝ} (hr : 0 < r)
    (hTrans : ∀ (j : Fin 4) (x : Fine) (Z : Mat), ‖Ad (V.val ⟨x, j, false⟩) Z‖ ≤ 2 * ‖Z‖) :
    RetainedGlobalBoundaryClaims D V r := by
  classical
  intro w hw σ _ _ f M hM hf Q hQ j y x hx hxy b
  refine ⟨GlobalBounds.Dbw_split (a₀ : ℂ) V j Q f hx, ?_⟩
  let x' := x - unit (SequenceAverages.N0 S) j
  by_cases hx' : x' ∈ Q
  · have h0 : b x = 0 := by simp [b, GlobalBounds.bDir, x', hx']
    rw [h0, norm_zero, mul_zero]
    exact mul_nonneg (Real.rpow_nonneg (mul_pos (a0_pos S) (aB_pos S y)).le _) (by positivity)
  have hClose : ∃ z ∉ D, Blocks.dinf z x ≤ 2 ∧ Blocks.dinf z x' ≤ 2 := by
    have hx'd : Blocks.dinf x' x ≤ 1 := by
      have h := dinf_add_unit' S x' j
      rw [show x' + unit (SequenceAverages.N0 S) j = x from sub_add_cancel _ _, Blocks.dinf_comm] at h
      exact h
    have self : Blocks.dinf x' x' ≤ 2 := by rw [dinf_self'']; norm_num
    rcases hQ with rfl | ⟨i, rfl⟩
    · exact ⟨x', hx', hx'd.trans (by norm_num), self⟩
    by_cases hx'D : x' ∈ D
    · have hOutside : x' + unit (SequenceAverages.N0 S) i ∉ D := fun h => hx' ⟨hx'D, h⟩
      have h1 := dinf_add_unit' S x' i
      have h2 := Blocks.dinf_triangle (x' + unit (SequenceAverages.N0 S) i) x' x
      exact ⟨_, hOutside, by omega, h1.trans (by norm_num)⟩
    · exact ⟨x', hx'D, hx'd.trans (by norm_num), self⟩
  obtain ⟨z, hz, hzx, hzx'⟩ := hClose
  have hx0 := retained_scale_zero_near_exterior hWide hz hzx
  have hx'0 := retained_scale_zero_near_exterior hWide hz hzx'
  have hb (t : Fine) (h0 : S.toDomSeq.sc t = 0) : bc S.toDomSeq t = t := by
    change Blocks.cen S.L (S.toDomSeq.sc t) t = t
    rw [h0, cen_zero S]
  let p : Bp S := ⟨bc S.toDomSeq x', bc_mem_detB S x'⟩
  have hY : y.1 = x :=
    ((SmallFieldDecay.sc_mem_blk S.toDomSeq y.2 hxy).2.symm).trans (hb x hx0)
  have hP : p.1 = x' := hb x' hx'0
  have hSy : spacing[y] = a₀ := by simp only [aB, hY, hx0, pow_zero, mul_one]
  have hSp : spacing[p] = a₀ := by simp only [aB, hP, hx'0, pow_zero, mul_one]
  have hDist : dB S y p ≤ 1 := by
    change S.dF y.1 p.1 ≤ 1
    rw [hY, hP, S.dF_comm, S.dF_eq]
    have h := S.wdist_unit_le x' j
    change wdist (S.toContSeq).D (S.ef x') (S.ef (x' + unit _ j)) ≤ _ at h
    rw [show x' + unit (SequenceAverages.N0 S) j = x from sub_add_cancel _ _,
      hx'0, Nat.zero_min, pow_zero, inv_one] at h
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one h
  have hW : w y ≤ Real.exp (r / 8) * w p := by
    exact (hw.2 y p).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (by nlinarith only [hDist, hr])) (hw.1 p).le)
  have hF := hf p () x' (mem_blk_bc S x')
  rw [hSp] at hF
  have ha : 0 < a₀ := a0_pos S
  have hc : a₀ ^ (-σ) * a₀ ^ σ = 1 := by rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
  have hF' : w p * a₀ ^ (-σ) * ‖f x'‖ ≤ M := calc
    _ = a₀ ^ (-σ) * (w p * ‖f x'‖) := by ring
    _ ≤ a₀ ^ (-σ) * (a₀ ^ σ * M) := mul_le_mul_of_nonneg_left hF (by positivity)
    _ = M := by rw [← mul_assoc, hc, one_mul]
  have hNb : ‖b x‖ ≤ 2 * a₀⁻¹ * ‖f x'‖ := by
    change ‖if x' ∈ Q then (0 : Mat) else (a₀ : ℂ)⁻¹ • Ad (V.val ⟨x, j, false⟩) (f x')‖ ≤ _
    rw [ite_eq_right hx', norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_left (hTrans j x (f x')) (by positivity)).trans_eq (by ring)
  have h := GlobalBounds.b_weighted ha (by linarith : r / 8 ≤ r) hW (hw.1 y).le (hw.1 p).le
    (norm_nonneg _) (norm_nonneg _) hNb hF'
  rw [hSy]
  have hCancel : a₀ ^ (σ - 1) * a₀ ^ (-(σ - 1)) = 1 := by
    rw [← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero]
  calc
    w y * ‖b x‖ = (a₀ ^ (σ - 1) * a₀ ^ (-(σ - 1))) * (w y * ‖b x‖) := by rw [hCancel, one_mul]
    _ = a₀ ^ (σ - 1) * (w y * a₀ ^ (-(σ - 1)) * ‖b x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- **Global bounds** for the actual retained propagators and the
boundary terms on a wide Dirichlet domain. -/
theorem retained_global_bounds : RetainedGlobalBoundsTheorem (N := N) (S := S) := by
  intro G hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β hBounds hr hB₀ hSep hSum
  let B := (S.L : ℝ)^4 * B₀ * S.toContSeq.c1 (1 / 2) (r / 2)
  have hB : 0 ≤ B := by dsimp only [B, Summation.ContSeq.c1]; positivity
  have hLe : B ≤ retainedGlobalBoundConstant S r B₀ := by
    change B ≤ (1 + 2 * Real.exp r) * B
    exact le_mul_of_one_le_left hB (by linarith only [(Real.exp_pos r).le])
  have hMono {ι : Type} {w : Bp S → ℝ} {σ M : ℝ} (hM : 0 ≤ M)
      {f : ι → Fine → Mat} (hf : RetainedWeightedValueBound w σ f (B * M)) :
      RetainedWeightedValueBound w σ f (retainedGlobalBoundConstant S r B₀ * M) := by
    intro y i x hx
    exact (hf y i x hx).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLe hM)
      (Real.rpow_nonneg (mul_pos (a0_pos S) (aB_pos S y)).le _))
  have h := retained_global_green_bounds hG hBounds hr hB₀ hSep hSum
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun hD hTrans => retained_global_boundary_bounds V hD hr hTrans⟩
  · intro w hw σ hσ f M hM hf hBound D G' P
    obtain ⟨hg, hdg, hLap, hp, hdp⟩ := h.scalar w hw σ hσ f M hM hf hBound
    exact ⟨hMono hM hg, hMono hM hdg, hMono hM hLap, hMono hM hp, hMono hM hdp⟩
  · intro w hw σ hσ f M hM hf hBound G'
    exact hMono hM (h.scalarDivergence w hw σ hσ f M hM hf hBound)
  · intro w hw σ hσ f M hM hBound Gs
    obtain ⟨hg, hdg⟩ := h.vector w hw σ hσ f M hM hBound
    exact ⟨hMono hM hg, fun i => hMono hM (hdg i)⟩
  · intro w hw σ hσ f M hM hBound Gs
    exact hMono hM (h.vectorDivergence w hw σ hσ f M hM hBound)

end

end CoreLean.WalkLocal
