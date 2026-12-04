import CoreLean.PropagatorsCorProjection
import CoreLean.SFVectorLap

/-! Physical-unit estimates for the wide-field scalar propagator. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge SFBounds SequenceOperators SmallFieldBlocks SmallFieldDecay
  CompressedInverse Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Fine → Mat
local notation "a₀" => SequenceAverages.a0 S

/-- Contract a family of scalar forms with physical differences of the
chosen sign. The backward branch is the covariant divergence. -/
noncomputable def physicalScalarDivergence (S : SeqDom)
    (V : Config N (SequenceAverages.N0 S)) (b : Bool)
    (f : Fin 4 → Site (SequenceAverages.N0 S) → Mat) :
    Site (SequenceAverages.N0 S) → Mat :=
  ∑ ν, physicalScalarDifference S V b ν (f ν)

omit [NeZero N] in
theorem physicalScalarDivergence_backward (V : Config N (SequenceAverages.N0 S))
    (f : Fin 4 → Form) :
    physicalScalarDivergence S V false f = Ds1L (a₀ : ℂ) V f := by
  funext x
  simp only [physicalScalarDivergence, Finset.sum_apply, Ds1L_apply, Ds1]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [physicalScalarDifference_apply]
  rfl

theorem norm_four_sum_le {E : Type*} [NormedAddCommGroup E] (v : Fin 4 → E) {C : ℝ}
    (h : ∀ i, ‖v i‖ ≤ C) : ‖∑ i, v i‖ ≤ 4 * C := by
  calc
    _ ≤ ∑ i, ‖v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, C := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

omit [NeZero N] in
theorem cutoff_holder_four_sum
    (U₀ V : Config N (SequenceAverages.N0 S)) (y : Bp S) {β H : ℝ}
    (f : Fin 4 → (Fine → Mat)) (h : ∀ ν, ScalarCutoffHolderBound U₀ V y β (f ν) H) :
    ScalarCutoffHolderBound U₀ V y β (fun x => ∑ ν, f ν x) (4 * H) := by
  have hn : ‖fun x => ∑ ν, f ν x‖ ≤ ∑ ν, ‖f ν‖ := by
    rw [show (fun x => ∑ ν, f ν x) = ∑ ν, f ν from by
      funext x
      simp only [Finset.sum_apply]]
    exact norm_sum_le _ _
  constructor
  · refine (add_le_add (holderNorm_sum_le S Finset.univ f) hn).trans ?_
    rw [← Finset.sum_add_distrib]
    exact (Finset.sum_le_sum fun ν _ => (h ν).1).trans_eq (by simp)
  · refine (holderNorm_sum_le S Finset.univ f).trans ?_
    calc
      _ ≤ ∑ _ν : Fin 4, (a₀ * aB S y) ^ (-β) * H := Finset.sum_le_sum fun ν _ => (h ν).2
      _ = _ := by simp; ring

omit [NeZero N] in
private theorem signed_difference_mem_lieC {G : GaugeGroup N} (hG : G.LieInput)
    (V : Config N (SequenceAverages.N0 S)) (hV : ∀ i z, V i z ∈ G.complexified)
    (f : Form) (hf : ∀ z, f z ∈ G.lieC) (b : Bool) (κ : Fin 4) (z : Fine) :
    Dd b V κ f z ∈ G.lieC := by
  let M := GaugeGroup.lieCSubmodule hG
  cases b
  · change (1 : ℂ)⁻¹ •
      (Ad (V κ (z - unit _ κ))⁻¹ (f (z - unit _ κ)) - f z) ∈ M
    exact M.smul_mem _ (M.sub_mem
      (GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hV κ _)) (hf _)) (hf z))
  · change (1 : ℂ)⁻¹ • (Ad (V κ z) (f (z + unit _ κ)) - f z) ∈ M
    exact M.smul_mem _ (M.sub_mem (GaugeGroup.Ad_mem_lieC hG (hV κ z) (hf _)) (hf z))

private theorem physical_scalar_source_difference {G : GaugeGroup N} (hG : G.LieInput)
    (V : Config N (SequenceAverages.N0 S)) (D : Set Fine)
    (hV : ∀ i z, V i z ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S V y x ∈ G.complexified)
    (hK : IsUnit (ckern (piD D) (DeltaS S.toDomSeq V (Wf S V))))
    (f : Form) (hf : ∀ z, f z ∈ G.lieC) (b : Bool) (κ : Fin 4) :
    Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
        (physicalScalarDifference S V b κ f) =
      (a₀ : ℂ) • Gp' S.toDomSeq V (Wf S V) D (Dd b V κ f) := by
  have ha : (a₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  change Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
    ((a₀ : ℂ)⁻¹ • DdL b V κ f) = _
  rw [DdL_apply, map_smul, physical_Gp_apply_lieC hG V D hV hW hK _
    (signed_difference_mem_lieC hG V hV f hf b κ), smul_smul,
    show (a₀ : ℂ)⁻¹ * (a₀ : ℂ) ^ 2 = a₀ by field_simp [ha]]

private theorem physical_scalar_mixed_difference {G : GaugeGroup N} (hG : G.LieInput)
    (V : Config N (SequenceAverages.N0 S)) (D : Set Fine)
    (hV : ∀ i z, V i z ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S V y x ∈ G.complexified)
    (hK : IsUnit (ckern (piD D) (DeltaS S.toDomSeq V (Wf S V))))
    (f : Form) (hf : ∀ z, f z ∈ G.lieC) (s t : Bool) (κ ν : Fin 4) :
    physicalScalarDifference S V s κ
        (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
          (physicalScalarDifference S V t ν f)) =
      Dd s V κ (Gp' S.toDomSeq V (Wf S V) D (Dd t V ν f)) := by
  have ha : (a₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  rw [physical_scalar_source_difference hG V D hV hW hK f hf t ν]
  change (a₀ : ℂ)⁻¹ • DdL s V κ
    ((a₀ : ℂ) • Gp' S.toDomSeq V (Wf S V) D (Dd t V ν f)) = _
  rw [map_smul, smul_smul, inv_mul_cancel₀ ha, one_smul, DdL_apply]

set_option maxHeartbeats 3200000 in
-- Convert both signed derivatives and the Laplacian using the actual retained scalar inverse.
/-- Physical pointwise bounds for the scalar propagator, either signed
output or source difference, and the covariant Laplacian. -/
theorem retained_scalar_propagator_pointwise
    {G : GaugeGroup N} (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S))
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (hM₃ : 3 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {δ B_sf B C_w : ℝ} (hC_w : 0 ≤ C_w) (hB_sf : 0 ≤ B_sf) (hB : 0 ≤ B)
    (hseries : RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD V δ B_sf C_w)
    (hpoint : ScalarWalkPlainPointwiseClaims hM hR hme heM hD V C_w B_sf B (δ / 2))
    (hV : ∀ i z, V i z ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S V y x ∈ G.complexified)
    (y p : Bp S) (f : Form) (hfG : ∀ z, f z ∈ G.lieC) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ z, z ∉ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1 → f z = 0)
    (hfA : ∀ z, ‖f z‖ ≤ A) {x : Fine} (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) :
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD)
    let w := Real.exp (-(δ / 2 * dB S y p)) * A
    let a_y := a₀ * aB S y
    ‖F f x‖ ≤ 96 * B_sf * a_y ^ 2 * w ∧
    (∀ b κ, ‖physicalScalarDifference S V b κ (F f) x‖ ≤ 96 * B * a_y * w) ∧
    (∀ b κ, ‖F (physicalScalarDifference S V b κ f) x‖ ≤ 96 * B * a_y * w) ∧
    ‖Lap (a₀ : ℂ) V (F f) x‖ ≤ 96 * B * w := by
  intro F w a_y
  let D := S.ef ⁻¹' ΩD
  let K := Gp' S.toDomSeq V (Wf S V) D
  have hK := hseries.scalarKernelUnit
  have ha := SequenceAverages.a0_pos S
  have haC : (a₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hF (g : Form) (hg : ∀ z, g z ∈ G.lieC) : F g = (a₀ : ℂ) ^ 2 • K g :=
    physical_Gp_apply_lieC hG V D hV hW hK g hg
  obtain ⟨hval, hdiff, hlap⟩ := retained_scalar_inverse_plain_pointwise hM hR hme heM hD
    hG V hM₃ hC_w hB_sf hB hseries hpoint y p f hA hf hfA
  refine ⟨?_, fun b κ => ?_, fun b κ => ?_, ?_⟩
  · rw [hF f hfG, Pi.smul_apply, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le]
    refine (mul_le_mul_of_nonneg_left ((norm_le_nrmB (K f) y hx).trans hval) (sq_nonneg a₀)).trans_eq ?_
    dsimp only [w, a_y]
    ring
  · rw [show physicalScalarDifference S V b κ (F f) =
        (a₀ : ℂ) • Dd b V κ (K f) from
      physical_Gp_difference_apply_lieC hG V D hV hW hK f hfG b κ]
    rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    refine (mul_le_mul_of_nonneg_left ((norm_le_nrmB (Dd b V κ (K f)) y hx).trans (hdiff b κ))
      ha.le).trans_eq ?_
    dsimp only [w, a_y]
    ring
  · have hSource := retained_scalar_inverse_source_difference hM hR hme heM hD
      hG V hM₃ hC_w hB hseries hpoint y p b κ f hA hf hfA
    rw [show F (physicalScalarDifference S V b κ f) = (a₀ : ℂ) • K (Dd b V κ f) from
      physical_scalar_source_difference hG V D hV hW hK f hfG b κ,
      Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    refine (mul_le_mul_of_nonneg_left ((norm_le_nrmB (K (Dd b V κ f)) y hx).trans hSource)
      ha.le).trans_eq ?_
    dsimp only [w, a_y]
    ring
  · rw [hF f hfG, Lap_scale' S, ← LapL_apply, map_smul, Pi.smul_apply, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero 2 haC), one_smul, LapL_apply]
    exact (norm_le_nrmB (Lap 1 V (K f)) y hx).trans hlap

omit [NeZero N] in
private theorem nrm2_smul_const (c : ℂ) (f : Form) (y : Bp S) :
    nrm2 S (c • f) y = ‖c‖ * nrm2 S f y := by
  simp only [nrm2, Pi.smul_apply, RegularAverages.hs2_smul, ← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

omit [NeZero N] in
private theorem nrm2_cutoff_le (ζ : Fine → ℝ) (f : Form) (y : Bp S) :
    nrm2 S (fun x => (ζ x : ℂ) • f x) y ≤ ‖ζ‖ * nrm2 S f y := by
  have hsum : (∑ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1, hs2 ((ζ x : ℂ) • f x)) ≤
      ‖ζ‖ ^ 2 * ∑ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1, hs2 (f x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [RegularAverages.hs2_smul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm ζ x) 2)
      (hs2_nonneg _)
  simpa only [nrm2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg ζ)] using
    Real.sqrt_le_sqrt hsum

set_option maxHeartbeats 3200000 in
-- Each physical signed difference contributes one inverse fine spacing.
/-- All six scalar block `L²` estimates for the actual propagator,
including a cutoff on the output and either sign of each difference. -/
theorem retained_scalar_propagator_block_L2
    {G : GaugeGroup N} (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S))
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (hM₃ : 3 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {δ B_sf B C_w : ℝ} (hC_w : 0 ≤ C_w) (hB : 0 ≤ B)
    (hseries : RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD V δ B_sf C_w)
    (hL2 : ScalarWalkL2Claims hM hR hme heM hD V C_w B δ)
    (hV : ∀ i z, V i z ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S V y x ∈ G.complexified)
    (y p : Bp S) (s t : Bool) (κ ν : Fin 4) (f : Form) (hfG : ∀ z, f z ∈ G.lieC)
    (hf : ∀ z, z ∉ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1 → f z = 0) (ζ : Fine → ℝ) :
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD)
    let Dₛ := physicalScalarDifference S V s κ
    let Dₜ := physicalScalarDifference S V t ν
    let w := 96 * B * Real.exp (-(δ / 2 * dB S y p)) * nrm2 S f p
    let a_y := a₀ * aB S y
    let out (g : Form) := nrm2 S (fun z => (ζ z : ℂ) • g z) y
    out (F f) ≤ ‖ζ‖ * (a_y ^ 2 * w) ∧
    out (Dₛ (F f)) ≤ ‖ζ‖ * (a_y * w) ∧
    out (Dₛ (Dₜ (F f))) ≤ ‖ζ‖ * w ∧
    out (Dₛ (F (Dₜ f))) ≤ ‖ζ‖ * w ∧
    out (F (Dₛ f)) ≤ ‖ζ‖ * (a_y * w) ∧
    out (F (Dₛ (Dₜ f))) ≤ ‖ζ‖ * w := by
  intro F Dₛ Dₜ w a_y out
  let K := Gp' S.toDomSeq V (Wf S V) (S.ef ⁻¹' ΩD)
  let d (b : Bool) (i : Fin 4) := DdL b V i
  let D (b : Bool) (i : Fin 4) := physicalScalarDifference S V b i
  let a : ℂ := a₀
  have ha := SequenceAverages.a0_pos S
  have haC : a ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have haNorm : ‖a‖ = a₀ := by dsimp only [a]; rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hScale (b : Bool) (i : Fin 4) (g : Form) : D b i g = a⁻¹ • d b i g := rfl
  have hCancel : a⁻¹ * a ^ 2 = a := by field_simp [haC]
  have hF (g : Form) (hg : ∀ z, g z ∈ G.lieC) : F g = a ^ 2 • K g :=
    physical_Gp_apply_lieC hG V _ hV hW hseries.scalarKernelUnit g hg
  have hOut (b : Bool) (i : Fin 4) (g : Form) (hg : ∀ z, g z ∈ G.lieC) :
      D b i (F g) = a • d b i (K g) := by
    rw [hScale, hF g hg, map_smul, smul_smul, hCancel]
  have hIn (b : Bool) (i : Fin 4) (g : Form) (hg : ∀ z, g z ∈ G.lieC) :
      F (D b i g) = a • K (d b i g) :=
    physical_scalar_source_difference hG V _ hV hW hseries.scalarKernelUnit g hg b i
  have hₜ : ∀ z, d t ν f z ∈ G.lieC := signed_difference_mem_lieC hG V hV f hfG t ν
  have hOut₂ : Dₛ (Dₜ (F f)) = d s κ (d t ν (K f)) := by
    change D s κ (D t ν (F f)) = _
    rw [hOut t ν f hfG, hScale, map_smul, smul_smul, inv_mul_cancel₀ haC, one_smul]
  have hMix : Dₛ (F (Dₜ f)) = d s κ (K (d t ν f)) :=
    physical_scalar_mixed_difference hG V _ hV hW hseries.scalarKernelUnit f hfG s t κ ν
  have hIn₂ : F (Dₛ (Dₜ f)) = K (d s κ (d t ν f)) := by
    change F (D s κ (D t ν f)) = _
    rw [hScale t]
    simp only [map_smul]
    rw [hIn s κ _ hₜ, smul_smul, inv_mul_cancel₀ haC, one_smul]
  have hCut (g : Form) : out g ≤ ‖ζ‖ * nrm2 S g y := nrm2_cutoff_le ζ g y
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := retained_scalar_inverse_block_L2 hM hR hme heM hD
    hG V hM₃ hC_w hB hseries hL2 y p s t κ ν f hf
  change nrm2 S (K f) y ≤ _ at h₀
  change nrm2 S (d s κ (K f)) y ≤ _ at h₁
  change nrm2 S (d s κ (d t ν (K f))) y ≤ _ at h₂
  change nrm2 S (d s κ (K (d t ν f))) y ≤ _ at h₃
  change nrm2 S (K (d s κ f)) y ≤ _ at h₄
  change nrm2 S (K (d s κ (d t ν f))) y ≤ _ at h₅
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hF f hfG]
    refine (hCut _).trans ?_
    rw [nrm2_smul_const, norm_pow, haNorm]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₀ (sq_nonneg a₀))
      (norm_nonneg ζ)).trans_eq ?_
    dsimp only [w, a_y]
    ring
  · rw [show Dₛ (F f) = a • d s κ (K f) from hOut s κ f hfG]
    refine (hCut _).trans ?_
    rw [nrm2_smul_const, haNorm]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ ha.le)
      (norm_nonneg ζ)).trans_eq ?_
    dsimp only [w, a_y]
    ring
  · rw [hOut₂]
    refine (hCut _).trans ((mul_le_mul_of_nonneg_left h₂ (norm_nonneg ζ)).trans_eq ?_)
    dsimp only [w]
    ring
  · rw [hMix]
    refine (hCut _).trans ((mul_le_mul_of_nonneg_left h₃ (norm_nonneg ζ)).trans_eq ?_)
    dsimp only [w]
    ring
  · rw [show F (Dₛ f) = a • K (d s κ f) from hIn s κ f hfG]
    refine (hCut _).trans ?_
    rw [nrm2_smul_const, haNorm]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₄ ha.le)
      (norm_nonneg ζ)).trans_eq ?_
    dsimp only [w, a_y]
    ring
  · rw [hIn₂]
    refine (hCut _).trans ((mul_le_mul_of_nonneg_left h₅ (norm_nonneg ζ)).trans_eq ?_)
    dsimp only [w]
    ring

omit [NeZero N] in
private theorem scalar_cutoff_holder_smul
    {U₀ V : Config N (SequenceAverages.N0 S)} {y : Bp S} {β H : ℝ} {g : Form}
    (c : ℂ) (h : ScalarCutoffHolderBound U₀ V y β g H) :
    ScalarCutoffHolderBound U₀ V y β (c • g) (‖c‖ * H) := by
  rcases h with ⟨hlocal, hglobal⟩
  constructor
  · calc
      _ ≤ ‖c‖ * holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) x => g x) +
          ‖c‖ * ‖g‖ :=
        add_le_add (holderNorm_const_smul_le V (S.toDomSeq.sc y.1) β c g) (norm_smul c g).le
      _ ≤ ‖c‖ * H := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hlocal (norm_nonneg c)
  · calc
      _ ≤ ‖c‖ * holderNorm S.L S.k U₀ β (fun (_ : Unit) x => g x) :=
        holderNorm_const_smul_le U₀ S.k β c g
      _ ≤ ‖c‖ * ((a₀ * aB S y) ^ (-β) * H) := mul_le_mul_of_nonneg_left hglobal (norm_nonneg c)
      _ = (a₀ * aB S y) ^ (-β) * (‖c‖ * H) := mul_left_comm _ _ _

/-- The physical cutoff Hölder bounds for signed output and source
differences, and for the mixed difference under the stronger source norm. -/
theorem retained_scalar_propagator_cutoff_holder
    {G : GaugeGroup N} (hG : G.LieInput) (U₀ V : Config N (SequenceAverages.N0 S))
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (hM₃ : 3 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {δ B_sf C_w β₀ η B₁ B₂ : ℝ} (hC_w : 0 ≤ C_w) (hB₁ : 0 ≤ B₁)
    (hseries : RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD V δ B_sf C_w)
    (hHolder : ScalarWalkFullHolderClaims hM hR hme heM hD U₀ V β₀ η C_w B₁ B₂ (δ / 2))
    (hV : ∀ i z, V i z ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S V y x ∈ G.complexified)
    (y p : Bp S) (β : ℝ) (hβ : 0 ≤ β) (hβ₀ : β ≤ β₀) (ζ : Fine → ℝ)
    {Z₀ Zβ : ℝ} (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (s t : Bool) (κ ν : Fin 4) (f : Form) (hfG : ∀ z, f z ∈ G.lieC) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → f x = 0) (hfA : ∀ x, ‖f x‖ ≤ A) :
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD)
    let Dₛ := physicalScalarDifference S V s κ
    let Dₜ := physicalScalarDifference S V t ν
    let cutoff (g : Form) := fun x => (ζ x : ℂ) • g x
    let weight := (Z₀ + Zβ) * Real.exp (-(δ / 2 * dB S y p))
    let H₁ := 96 * (B₁ * (a₀ * aB S y) * weight * A)
    ScalarCutoffHolderBound U₀ V y β (cutoff (Dₛ (F f))) H₁ ∧
    ScalarCutoffHolderBound U₀ V y β (cutoff (F (Dₜ f))) H₁ ∧
    (0 ≤ B₂ → β + η ≤ 1 → ∀ {B : ℝ}, 0 ≤ B →
      holderNorm S.L (S.toDomSeq.sc p.1) U₀ (β + η) (fun (_ : Unit) x => f x) ≤ B →
      ScalarCutoffHolderBound U₀ V y β (cutoff (Dₛ (F (Dₜ f)))) (96 * (B₂ * weight * (B + A)))) := by
  intro F Dₛ Dₜ cutoff weight H₁
  let D := S.ef ⁻¹' ΩD
  let K := Gp' S.toDomSeq V (Wf S V) D
  have hK := hseries.scalarKernelUnit
  have hscale (g : Form)
      (hg : ScalarCutoffHolderBound U₀ V y β (cutoff g)
        (96 * (B₁ * aB S y * (Z₀ + Zβ) * Real.exp (-(δ / 2 * dB S y p)) * A))) :
      ScalarCutoffHolderBound U₀ V y β (cutoff ((a₀ : ℂ) • g)) H₁ := by
    have h := scalar_cutoff_holder_smul (a₀ : ℂ) hg
    rw [Complex.norm_real, Real.norm_of_nonneg (SequenceAverages.a0_pos S).le] at h
    have hcut : cutoff ((a₀ : ℂ) • g) = (a₀ : ℂ) • cutoff g := by
      ext x : 1
      change (ζ x : ℂ) • ((a₀ : ℂ) • g x) = (a₀ : ℂ) • ((ζ x : ℂ) • g x)
      rw [smul_smul, smul_smul, mul_comm (ζ x : ℂ)]
    rw [hcut]
    convert h using 1
    dsimp only [H₁, weight]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [show Dₛ (F f) = (a₀ : ℂ) • Dd s V κ (K f) from
      physical_Gp_difference_apply_lieC hG V D hV hW hK f hfG s κ]
    exact hscale _ (retained_scalar_inverse_cutoff_output_holder hM hR hme heM hD hG U₀ V
      hM₃ hC_w hB₁ hseries hHolder y p β hβ hβ₀ ζ hZ₀ hZβ hζ s κ f hA hf hfA)
  · rw [show F (Dₜ f) = (a₀ : ℂ) • K (Dd t V ν f) from
      physical_scalar_source_difference hG V D hV hW hK f hfG t ν]
    exact hscale _ (retained_scalar_inverse_cutoff_source_holder hM hR hme heM hD hG U₀ V
      hM₃ hC_w hB₁ hseries hHolder y p β hβ hβ₀ ζ hZ₀ hZβ hζ t ν f hA hf hfA)
  · intro hB₂ hβη B hB hfB
    rw [show Dₛ (F (Dₜ f)) = Dd s V κ (K (Dd t V ν f)) from
      physical_scalar_mixed_difference hG V D hV hW hK f hfG s t κ ν]
    simpa only [weight, mul_assoc, cutoff, K, D, Gp'] using
      retained_scalar_inverse_cutoff_mixed_holder hM hR hme heM hD hG U₀ V
        hM₃ hC_w hB₂ hseries hHolder y p β hβ hβ₀ hβη ζ hZ₀ hZβ hζ s t κ ν f hA hB hf hfA hfB

/-- The physical scalar propagator with one signed difference at each
endpoint has the same pointwise bound as the unscaled mixed inverse. -/
theorem retained_scalar_propagator_mixed_pointwise
    {G : GaugeGroup N} (hG : G.LieInput) (U₀ V : Config N (SequenceAverages.N0 S))
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (hM₃ : 3 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {δ B_sf C_w C η : ℝ} (hC_w : 0 ≤ C_w) (hC : 0 ≤ C)
    (hseries : RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD V δ B_sf C_w)
    (hpoint : ScalarWalkMixedPointwiseClaims hM hR hme heM hD U₀ V η C_w C (δ / 2) 1)
    (hV : ∀ i z, V i z ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S V y x ∈ G.complexified)
    (y p : Bp S) (s t : Bool) (κ ν : Fin 4) (f : Form) (hfG : ∀ z, f z ∈ G.lieC) {γ A B : ℝ}
    (hγ : η ≤ γ) (hγ₁ : γ ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → f x = 0) (hfA : ∀ x, ‖f x‖ ≤ A)
    (hfB : holderNorm S.L (S.toDomSeq.sc p.1) U₀ γ (fun (_ : Unit) x => f x) ≤ B) :
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD)
    nrmB S (physicalScalarDifference S V s κ (F (physicalScalarDifference S V t ν f))) y ≤
      96 * C * Real.exp (-(δ / 2 * dB S y p)) * (B + A) := by
  dsimp only
  rw [physical_scalar_mixed_difference hG V _ hV hW hseries.scalarKernelUnit f hfG s t κ ν]
  exact retained_scalar_inverse_mixed_pointwise hM hR hme heM hD hG U₀ V
    hM₃ hC_w hC hseries hpoint y p s t κ ν f hγ hγ₁ hA hB hf hfA hfB

/-- The physical source divergence bounds on an ordinary block-supported
family and on an enlarged-block family with a Hölder modulus. -/
theorem retained_scalar_propagator_source_pointwise
    {G : GaugeGroup N} (hG : G.LieInput) (U₀ V : Config N (SequenceAverages.N0 S))
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (hM₃ : 3 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {δ B_sf C_w B C η : ℝ} (hC_w : 0 ≤ C_w) (hB_sf : 0 ≤ B_sf) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hseries : RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD V δ B_sf C_w)
    (hplain : ScalarWalkPlainPointwiseClaims hM hR hme heM hD V C_w B_sf B (δ / 2))
    (hpoint : ScalarWalkMixedPointwiseClaims hM hR hme heM hD U₀ V η C_w C (δ / 2) 1)
    (hV : ∀ i z, V i z ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S V y x ∈ G.complexified)
    (y p : Bp S) (s t : Bool) (κ : Fin 4) (f : Fin 4 → Form) (hfG : ∀ ν z, f ν z ∈ G.lieC)
    {A : ℝ} (hA : 0 ≤ A) (hfA : ∀ ν z, ‖f ν z‖ ≤ A)
    {x : Fine} (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) :
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD)
    let Dₛ := physicalScalarDifference S V s κ
    let K := physicalScalarDivergence S V t f
    let E := Real.exp (-(δ / 2 * dB S y p))
    ((∀ ν z, z ∉ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1 → f ν z = 0) →
      ‖F K x‖ ≤ 4 * (96 * B * (a₀ * aB S y) * (E * A))) ∧
    ((∀ ν z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → f ν z = 0) →
      ∀ {γ H : ℝ}, η ≤ γ → γ ≤ 1 → 0 ≤ H →
      (∀ ν, holderNorm S.L (S.toDomSeq.sc p.1) U₀ γ (fun (_ : Unit) z => f ν z) ≤ H) →
      ‖Dₛ (F K) x‖ ≤ 4 * (96 * C * E * (H + A))) := by
  intro F Dₛ K E
  dsimp only [K]
  simp only [physicalScalarDivergence, map_sum, Finset.sum_apply]
  constructor
  · intro hf
    exact norm_four_sum_le _ fun ν =>
      (retained_scalar_propagator_pointwise hG V hM hR hme heM hM₃ hD hC_w hB_sf hB
        hseries hplain hV hW y p (f ν) (hfG ν) hA (hf ν) (hfA ν) hx).2.2.1 t ν
  · intro hf γ H hγ hγ₁ hH hfH
    refine norm_four_sum_le _ fun ν => ?_
    have hν := retained_scalar_propagator_mixed_pointwise hG U₀ V hM hR hme heM hM₃ hD
      hC_w hC hseries hpoint hV hW y p s t κ ν (f ν) (hfG ν) hγ hγ₁ hA hH (hf ν) (hfA ν) (hfH ν)
    exact (norm_le_nrmB (Dₛ (F (physicalScalarDifference S V t ν (f ν)))) y hx).trans hν

/-- The two cutoff Hölder estimates with a contracted scalar source. -/
theorem retained_scalar_propagator_source_cutoff_holder
    {G : GaugeGroup N} (hG : G.LieInput) (U₀ V : Config N (SequenceAverages.N0 S))
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (hM₃ : 3 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {δ B_sf C_w β₀ η B₁ B₂ : ℝ} (hC_w : 0 ≤ C_w) (hB₁ : 0 ≤ B₁)
    (hseries : RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD V δ B_sf C_w)
    (hHolder : ScalarWalkFullHolderClaims hM hR hme heM hD U₀ V β₀ η C_w B₁ B₂ (δ / 2))
    (hV : ∀ i z, V i z ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S V y x ∈ G.complexified)
    (y p : Bp S) (β : ℝ) (hβ : 0 ≤ β) (hβ₀ : β ≤ β₀) (ζ : Fine → ℝ)
    {Z₀ Zβ : ℝ} (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (s t : Bool) (κ : Fin 4) (f : Fin 4 → Form) (hfG : ∀ ν z, f ν z ∈ G.lieC)
    {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ ν x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → f ν x = 0)
    (hfA : ∀ ν x, ‖f ν x‖ ≤ A) :
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD)
    let Dₛ := physicalScalarDifference S V s κ
    let K := physicalScalarDivergence S V t f
    let cut (g : Form) := fun x => (ζ x : ℂ) • g x
    let E := (Z₀ + Zβ) * Real.exp (-(δ / 2 * dB S y p))
    ScalarCutoffHolderBound U₀ V y β (cut (F K)) (4 * (96 * (B₁ * (a₀ * aB S y) * E * A))) ∧
    (0 ≤ B₂ → β + η ≤ 1 → ∀ {H : ℝ}, 0 ≤ H →
      (∀ ν, holderNorm S.L (S.toDomSeq.sc p.1) U₀ (β + η) (fun (_ : Unit) z => f ν z) ≤ H) →
      ScalarCutoffHolderBound U₀ V y β (cut (Dₛ (F K))) (4 * (96 * (B₂ * E * (H + A))))) := by
  intro F Dₛ K cut E
  let J (ν : Fin 4) := physicalScalarDifference S V t ν (f ν)
  have hK : K = ∑ ν, J ν := rfl
  have hν (ν : Fin 4) := retained_scalar_propagator_cutoff_holder hG U₀ V hM hR hme heM
    hM₃ hD hC_w hB₁ hseries hHolder hV hW y p β hβ hβ₀ ζ hZ₀ hZβ hζ
    s t κ ν (f ν) (hfG ν) hA (hf ν) (hfA ν)
  constructor
  · have he : cut (F K) = fun x => ∑ ν, cut (F (J ν)) x := by
      funext x
      simp only [cut, hK, map_sum, Finset.sum_apply, Finset.smul_sum]
    rw [he]
    exact cutoff_holder_four_sum U₀ V y _ (fun ν => (hν ν).2.1)
  · intro hB₂ hβη H hH hfH
    have he : cut (Dₛ (F K)) = fun x => ∑ ν, cut (Dₛ (F (J ν))) x := by
      funext x
      simp only [cut, hK, map_sum, Finset.sum_apply, Finset.smul_sum]
    rw [he]
    exact cutoff_holder_four_sum U₀ V y _ (fun ν => (hν ν).2.2 hB₂ hβη hH (hfH ν))

/-- The physical block norm, with the fine site volume `a₀⁴`. -/
noncomputable def physicalScalarBlockL2 (y : Bp S) (f : Form) : ℝ :=
  a₀ ^ 2 * nrm2 S f y

/-- The block norm of a family of scalar forms sums the squares of the
physical norms over the direction indices. -/
noncomputable def physicalScalarFamilyBlockL2 {ι : Type*} [Fintype ι] (y : Bp S) (f : ι → Form) : ℝ :=
  Real.sqrt (∑ ν, physicalScalarBlockL2 y (f ν) ^ 2)

theorem sqrt_sum_sq_le {ι : Type*} [Fintype ι] (v : ι → ℝ) {H : ℝ}
    (hH : 0 ≤ H) (h : ∀ ν, 0 ≤ v ν ∧ v ν ≤ H) :
    Real.sqrt (∑ ν, v ν ^ 2) ≤ Real.sqrt (Fintype.card ι : ℝ) * H := by
  calc
    _ ≤ Real.sqrt (∑ _ν : ι, H ^ 2) := Real.sqrt_le_sqrt
      (Finset.sum_le_sum fun ν _ => pow_le_pow_left₀ (h ν).1 (h ν).2 2)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hH]

theorem le_sqrt_sum_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) (hi : 0 ≤ v i) :
    v i ≤ Real.sqrt (∑ ν, v ν ^ 2) := by
  calc
    _ = Real.sqrt (v i ^ 2) := (Real.sqrt_sq hi).symm
    _ ≤ _ := Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (v j))
      (Finset.mem_univ i))

theorem sqrt_card_fin4 : Real.sqrt (Fintype.card (Fin 4) : ℝ) = 2 := by
  have h : (Fintype.card (Fin 4) : ℝ) = (2 : ℝ) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

theorem sqrt_card_fin4_prod : Real.sqrt (Fintype.card (Fin 4 × Fin 4) : ℝ) = 4 := by
  have h : (Fintype.card (Fin 4 × Fin 4) : ℝ) = (4 : ℝ) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

set_option maxHeartbeats 2200000 in
/-- All six physical scalar block `L²` estimates with the full output
gradients and contracted sources, for either sign of each difference. -/
theorem retained_scalar_propagator_family_block_L2
    {G : GaugeGroup N} (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S))
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (hM₃ : 3 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {δ B_sf B C_w : ℝ} (hC_w : 0 ≤ C_w) (hB : 0 ≤ B)
    (hseries : RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD V δ B_sf C_w)
    (hL2 : ScalarWalkL2Claims hM hR hme heM hD V C_w B δ)
    (hV : ∀ i z, V i z ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S V y x ∈ G.complexified)
    (y p : Bp S) (s t : Bool) (ζ : Fine → ℝ) :
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD)
    let D := physicalScalarDifference S V
    let div := physicalScalarDivergence S V
    let cut := hmulL ζ
    let out (g : Form) := physicalScalarBlockL2 y (cut g)
    let W := ‖ζ‖ * (96 * B * Real.exp (-(δ / 2 * dB S y p)))
    let a_y := a₀ * aB S y
    let admissible (f : Form) := (∀ z, f z ∈ G.lieC) ∧
      ∀ z, z ∉ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1 → f z = 0
    (∀ f, admissible f →
      let E := W * physicalScalarBlockL2 p f
      out (F f) ≤ a_y ^ 2 * E ∧
      physicalScalarFamilyBlockL2 y (fun κ => cut (D s κ (F f))) ≤ 2 * (a_y * E) ∧
      physicalScalarFamilyBlockL2 y (fun q : Fin 4 × Fin 4 => cut (D s q.1 (D t q.2 (F f)))) ≤
        4 * E) ∧
    (∀ f : Fin 4 → Form, (∀ ν, admissible (f ν)) →
      let E := W * physicalScalarFamilyBlockL2 p f
      out (F (div t f)) ≤ 4 * (a_y * E) ∧
      physicalScalarFamilyBlockL2 y (fun κ => cut (D s κ (F (div t f)))) ≤ 8 * E) ∧
    (∀ f : Fin 4 → Fin 4 → Form, (∀ κ ν, admissible (f κ ν)) →
      out (F (div s (fun κ => div t (f κ)))) ≤
        16 * (W * physicalScalarFamilyBlockL2 p (fun q : Fin 4 × Fin 4 => f q.1 q.2))) := by
  intro F D div cut out W a_y admissible
  let E (f : Form) := 96 * B * Real.exp (-(δ / 2 * dB S y p)) * nrm2 S f p
  have hW₀ : 0 ≤ W := by dsimp only [W]; positivity
  have hay : 0 ≤ a_y := mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le
  have hpos (p : Bp S) (f : Form) : 0 ≤ physicalScalarBlockL2 p f :=
    mul_nonneg (sq_nonneg _) (nrm2_nonneg S f p)
  have hcut (f g : Form) (c : ℝ)
      (h : nrm2 S (cut g) y ≤ ‖ζ‖ * (c * E f)) :
      out g ≤ c * (W * physicalScalarBlockL2 p f) := by
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg a₀)).trans_eq ?_
    dsimp only [W, E, physicalScalarBlockL2]
    ring
  have hSingle (f : Form) (hf : admissible f) (b d : Bool) (κ ν : Fin 4) :=
    retained_scalar_propagator_block_L2 hG V hM hR hme heM hM₃ hD hC_w hB hseries hL2 hV hW
      y p b d κ ν f hf.1 hf.2 ζ
  have hfamily {ι : Type} [Fintype ι] (f : ι → Form) {H : ℝ}
      (hH : 0 ≤ H) (h : ∀ ν, out (f ν) ≤ H) :
      physicalScalarFamilyBlockL2 y (fun ν => cut (f ν)) ≤ Real.sqrt (Fintype.card ι : ℝ) * H :=
    sqrt_sum_sq_le _ hH (fun ν => ⟨hpos y _, h ν⟩)
  have hcomponent {ι : Type} [Fintype ι] (f : ι → Form) (ν : ι) :
      physicalScalarBlockL2 p (f ν) ≤ physicalScalarFamilyBlockL2 p f :=
    le_sqrt_sum_sq _ ν (hpos p _)
  have hsum (f : Fin 4 → Form) {H : ℝ} (h : ∀ ν, out (f ν) ≤ H) :
      out (∑ ν, f ν) ≤ 4 * H := by
    calc
      _ ≤ ∑ ν, out (f ν) := by
        dsimp only [out, physicalScalarBlockL2]
        rw [map_sum, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (nrm2_sum_le y _) (sq_nonneg a₀)
      _ ≤ _ := (Finset.sum_le_sum fun ν _ => h ν).trans_eq (by simp)
  refine ⟨?_, ?_, ?_⟩
  · intro f hf Ef
    have hE : 0 ≤ Ef := mul_nonneg hW₀ (hpos p f)
    refine ⟨hcut f (F f) (a_y ^ 2) (hSingle f hf s t 0 0).1, ?_, ?_⟩
    · have h := hfamily (fun κ : Fin 4 => D s κ (F f)) (mul_nonneg hay hE)
        (fun κ => hcut f (D s κ (F f)) a_y (hSingle f hf s t κ 0).2.1)
      simpa only [sqrt_card_fin4] using h
    · have h := hfamily (fun q : Fin 4 × Fin 4 => D s q.1 (D t q.2 (F f))) hE (fun q => by
        have hq := hcut f (D s q.1 (D t q.2 (F f))) 1 (by
          rw [one_mul]
          exact (hSingle f hf s t q.1 q.2).2.2.1)
        simpa only [one_mul] using hq)
      simpa only [sqrt_card_fin4_prod] using h
  · intro f hf Ef
    have hE : 0 ≤ Ef := mul_nonneg hW₀ (Real.sqrt_nonneg _)
    constructor
    · dsimp only [div]
      simp only [physicalScalarDivergence, map_sum]
      refine hsum (fun ν => F (D t ν (f ν))) (H := a_y * Ef) fun ν => ?_
      exact (hcut (f ν) (F (D t ν (f ν))) a_y (hSingle (f ν) (hf ν) t t ν ν).2.2.2.2.1).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcomponent f ν) hW₀) hay)
    · have hκ (κ : Fin 4) : out (D s κ (F (div t f))) ≤ 4 * Ef := by
        dsimp only [div]
        simp only [physicalScalarDivergence, map_sum]
        refine hsum (fun ν => D s κ (F (D t ν (f ν)))) fun ν => ?_
        have h := hcut (f ν) (D s κ (F (D t ν (f ν)))) 1 (by
          rw [one_mul]
          exact (hSingle (f ν) (hf ν) s t κ ν).2.2.2.1)
        rw [one_mul] at h
        exact h.trans (mul_le_mul_of_nonneg_left (hcomponent f ν) hW₀)
      have H := hfamily (fun κ : Fin 4 => D s κ (F (div t f))) (H := 4 * Ef)
        (mul_nonneg (by norm_num) hE) hκ
      exact H.trans_eq (by rw [sqrt_card_fin4]; ring)
  · intro f hf
    let K (q : Fin 4 × Fin 4) := f q.1 q.2
    dsimp only [div]
    simp only [physicalScalarDivergence, map_sum]
    have h := hsum (fun κ => ∑ ν, F (D s κ (D t ν (f κ ν))))
      (H := 4 * (W * physicalScalarFamilyBlockL2 p K))
      (fun κ => hsum (fun ν => F (D s κ (D t ν (f κ ν)))) fun ν => by
        have h := hcut (f κ ν) (F (D s κ (D t ν (f κ ν)))) 1 (by
          rw [one_mul]
          exact (hSingle (f κ ν) (hf κ ν) s t κ ν).2.2.2.2.2)
        rw [one_mul] at h
        exact h.trans (mul_le_mul_of_nonneg_left (hcomponent K (κ, ν)) hW₀))
    exact h.trans_eq (by dsimp only [K]; ring)

end CoreLean.WalkLocal
