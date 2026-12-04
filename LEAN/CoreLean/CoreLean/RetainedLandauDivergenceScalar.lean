import CoreLean.RetainedLandauDivergenceVertexBounds
import CoreLean.PropagatorsCorScalarProjectionWeighted

/-! Scalar Green and projection responses in arbitrary Landau weights. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceAverages SequenceOperators
  PairConcrete Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "a₀" => SequenceAverages.a0 S
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" y "]" => (a₀ * aB S y)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Gp[" hG "," V "," ΩD "]" =>
  Gp S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
local notation "PD[" hG "," V "," ΩD "]" =>
  PsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)

set_option maxRecDepth 4096 in
/-- Sum the scalar block response in an arbitrary positive weight
of the prescribed rate. -/
theorem retained_landau_scalar_of_blocks {ι : Type*} [Fintype ι]
    {G : GaugeGroup N} (hG : G.LieInput) (T : (ι → Scalars) →ₗ[ℂ] Scalars)
    (w : Bp S → ℝ) {ρ r σ q C c M : ℝ} (hw : landauWeightOfRate ρ w)
    (hScale : 4 * Real.log S.L ≤ ρ * RM) (hσ : |σ| ≤ 4)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (y : Bp S) (x : Fine)
    (hSum : (∑ p : Bp S, Real.exp (-((r - 2 * ρ) * dB S y p))) ≤ c)
    (hRow : ∀ (p : Bp S) (F : ι → Scalars) (A : ℝ), 0 ≤ A →
      (∀ i z, F i z ∈ G.lieC) → (∀ i z, z ∉ block[p] → F i z = 0) →
      (∀ i z, ‖F i z‖ ≤ A) → ‖T F x‖ ≤ C * spacing[y]^q * Real.exp (-(r * dB S y p)) * A)
    (f : ι → Scalars) (hf : ∀ i z, f i z ∈ G.lieC)
    (hWeight : ∀ p i z, z ∈ block[p] → w p * ‖f i z‖ ≤ spacing[p]^σ * M) :
    w y * ‖T f x‖ ≤ (S.L : ℝ)^(4 : ℝ) * C * c * spacing[y]^(σ + q) * M := by
  classical
  let center (z : Fine) : Bp S := ⟨bc S.toDomSeq z, bc_mem_detB S z⟩
  let fp (p : Bp S) := WalkGSeries.rst center p f
  let Λ (p : Bp S) := spacing[p]^σ * M / w p
  have hSpacing (p : Bp S) : 0 < spacing[p] := mul_pos (a0_pos S) (aB_pos S p)
  have hΛ (p : Bp S) : 0 ≤ Λ p :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg (hSpacing p).le _) hM) (hw.1 p).le
  have hBlock (p : Bp S) (z : Fine) (hp : center z = p) : z ∈ block[p] := by
    have h := congrArg Subtype.val hp
    simpa only [show bc S.toDomSeq z = p.1 from h] using mem_blk_bc S z
  have hBound (p : Bp S) : ‖T (fp p) x‖ ≤ C * spacing[y]^q * Real.exp (-(r * dB S y p)) * Λ p := by
    refine hRow p (fp p) (Λ p) (hΛ p) ?_ ?_ ?_
    · intro i z
      dsimp only [fp, WalkGSeries.rst]
      split_ifs
      · exact hf i z
      · exact (GaugeGroup.lieCSubmodule hG).zero_mem
    · intro i z hz
      exact ite_eq_right fun hp => hz (hBlock p z hp)
    · intro i z
      dsimp only [fp, WalkGSeries.rst]
      split_ifs with hp
      · exact (le_div_iff₀ (hw.1 p)).mpr (by rw [mul_comm]; exact hWeight p i z (hBlock p z hp))
      · rw [norm_zero]; exact hΛ p
  have hMass (p : Bp S) : w p * Λ p ≤ spacing[p]^σ * M := by
    dsimp only [Λ]
    field_simp [(hw.1 p).ne'] <;> rfl
  have hSplit : T f x = ∑ p : Bp S, T (fp p) x := by
    conv_lhs => rw [← WalkGSeries.sum_rst center f]
    rw [map_sum, Finset.sum_apply]
  have hVal : ‖T f x‖ ≤ ∑ p : Bp S, C * spacing[y]^q * Real.exp (-(r * dB S y p)) * Λ p := by
    rw [hSplit]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => hBound p)
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have h := GlobalBounds.weighted_kernel_bound (Finset.univ : Finset (Bp S))
    (fun p => S.toDomSeq.sc p.1) (dB S) w Λ
    (δ := r) (θ := ρ) (B₀ := C) (p := q) hL (a0_pos S) S.RMS_pos hScale hσ hC hM
    (dB_nonneg S) (fun p p' => sc_sub_le_dF S p.1 p'.1) hw.2 (fun p => (hw.1 p).le) hΛ
    (fun p _ => by simpa only [mul_comm a₀, aB] using hMass p) (y := y) hSum
    (by simpa only [mul_comm a₀, aB] using hVal)
  simpa only [mul_comm a₀, aB] using h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
-- Apply the same block sum to the value, gradient and Laplacian kernels.
/-- The scalar Green gain, including the covariant Laplacian, in any
positive determining-block weight of the prescribed rate. -/
theorem retained_landau_scalar_green_weighted {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β₀ ε B₀ Bβ B'₀ B'β σ c M : ℝ}
    (hP : ScalarPhysicalPropagatorClaims hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (w : Bp S → ℝ) (hw : landauWeightOfRate ρ w)
    (hScale : 4 * Real.log S.L ≤ ρ * RM) (hσ : |σ| ≤ 4)
    (hB₀ : 0 ≤ B₀) (hM : 0 ≤ M) (y : Bp S) (x : Fine) (hx : x ∈ block[y])
    (hSum : (∑ p : Bp S, Real.exp (-((r - 2 * ρ) * dB S y p))) ≤ c)
    (f : Scalars) (hf : ∀ z, f z ∈ G.lieC)
    (hWeight : ∀ p z, z ∈ block[p] → w p * ‖f z‖ ≤ spacing[p]^σ * M) :
    let F := Gp[hG,V,ΩD]
    let B := (S.L : ℝ)^(4 : ℝ) * B₀ * c
    w y * ‖F f x‖ ≤ B * spacing[y]^(σ + 2) * M ∧
    (∀ b κ, w y * ‖physicalScalarDifference S V b κ (F f) x‖ ≤ B * spacing[y]^(σ + 1) * M) ∧
    w y * ‖Lap (a₀ : ℂ) V (F f) x‖ ≤ B * spacing[y]^σ * M := by
  intro F B
  refine ⟨?_, ?_, ?_⟩
  · refine retained_landau_scalar_of_blocks hG (F ∘ₗ LinearMap.proj ()) w hw hScale hσ
      hB₀ hM y x hSum ?_ (fun (_ : Unit) => f) (fun _ => hf) (fun p _ => hWeight p)
    intro p f' A hA hf' hs hN
    have h := (hP.pointwise y p x hx (f' ()) A hA (hf' ()) (hs ()) (hN ())).1
    refine h.trans_eq ?_
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    ring
  · intro b κ
    refine retained_landau_scalar_of_blocks hG
      (physicalScalarDifference S V b κ ∘ₗ F ∘ₗ LinearMap.proj ()) w hw hScale hσ
      hB₀ hM y x hSum ?_ (fun (_ : Unit) => f) (fun _ => hf) (fun p _ => hWeight p)
    intro p f' A hA hf' hs hN
    have h := (hP.pointwise y p x hx (f' ()) A hA (hf' ()) (hs ()) (hN ())).2.1 b κ
    refine h.trans_eq ?_
    rw [Real.rpow_one]
    ring
  · conv_rhs => rw [← add_zero σ]
    refine retained_landau_scalar_of_blocks hG
      (Ds1L (a₀ : ℂ) V ∘ₗ D0L (a₀ : ℂ) V ∘ₗ F ∘ₗ LinearMap.proj ()) w hw hScale hσ
      hB₀ hM y x hSum ?_ (fun (_ : Unit) => f) (fun _ => hf) (fun p _ => hWeight p)
    intro p f' A hA hf' hs hN
    have h := (hP.pointwise y p x hx (f' ()) A hA (hf' ()) (hs ()) (hN ())).2.2
    refine h.trans_eq ?_
    rw [Real.rpow_zero]
    ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
-- The source-block cardinality cancels the physical kernel volume.
private theorem retained_landau_projection_block_row {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)}
    {r B₀ A : ℝ} (hP : RetainedProjectionKernelClaims hG V ΩD r B₀)
    (hB₀ : 0 ≤ B₀) (y p : Bp S) (x : Fine) (hx : x ∈ block[y])
    (f : Scalars) (hA : 0 ≤ A) (hf : ∀ z, f z ∈ G.lieC)
    (hSupp : ∀ z, z ∉ block[p] → f z = 0) (hValue : ∀ z, ‖f z‖ ≤ A) :
    ‖PD[hG,V,ΩD] f x‖ ≤ B₀ * Real.exp (-((r / 2) * dB S y p)) * A := by
  classical
  let P := PD[hG,V,ΩD]
  let C := B₀ * Real.exp (-((r / 2) * dB S y p))
  let v := (aB S p ^ 4)⁻¹
  have ha := a0_pos S
  have hp := aB_pos S p
  have hSplit : f = ∑ z ∈ block[p], Pi.single z (f z) := by
    funext z
    rw [Finset.sum_apply]
    by_cases hz : z ∈ block[p]
    · rw [Finset.sum_eq_single_of_mem z hz]
      · simp
      · intro z' _ hn
        simp [Pi.single_eq_of_ne (Ne.symm hn)]
    · rw [hSupp z hz]
      symm
      refine Finset.sum_eq_zero fun z' hz' => ?_
      have hn : z ≠ z' := by intro h; subst z'; exact hz hz'
      exact Pi.single_eq_of_ne hn _
  have hPoint (z : Fine) (hz : z ∈ block[p]) : ‖P (Pi.single z (f z)) x‖ ≤ C * v * A := by
    have h := (hP.2 y p (f z) (hf z) (fun _ => 0) (fun _ => (G.lieCSubmodule hG).zero_mem)
      x hx z hz).1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (zpow_pos ha _).le] at h
    have hVol : (a₀ ^ (-4 : ℤ)) * v = spacing[p]^(-4 : ℤ) := by
      rw [mul_zpow]
      dsimp only [v]
      norm_num [zpow_neg]
    rw [← hVol] at h
    refine le_of_mul_le_mul_left ?_ (zpow_pos ha (-4 : ℤ))
    calc
      _ ≤ B₀ * (a₀ ^ (-4 : ℤ) * v) * Real.exp (-((r / 2) * dB S y p)) * ‖f z‖ := h
      _ ≤ B₀ * (a₀ ^ (-4 : ℤ) * v) * Real.exp (-((r / 2) * dB S y p)) * A :=
        mul_le_mul_of_nonneg_left (hValue z) (by dsimp only [v]; positivity)
      _ = _ := by dsimp only [C]; ring
  have hCard : ((block[p]).card : ℝ) = aB S p ^ 4 := by
    rw [card_Blk S p.2, aB, ← pow_mul, Nat.mul_comm 4]
  change ‖P f x‖ ≤ C * A
  calc
    _ = ‖∑ z ∈ block[p], P (Pi.single z (f z)) x‖ := by
      conv_lhs => rw [hSplit, map_sum, Finset.sum_apply]
    _ ≤ ∑ z ∈ block[p], ‖P (Pi.single z (f z)) x‖ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ block[p], C * v * A := Finset.sum_le_sum hPoint
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hCard]; dsimp only [v]; field_simp [hp.ne']

/-- The scalar determining-site projection preserves input order in an
arbitrary positive Landau weight, with summation at rate `r/2 - 2ρ`. -/
theorem retained_landau_scalar_projection_weighted {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)}
    {r ρ B₀ σ c M : ℝ} (hP : RetainedProjectionKernelClaims hG V ΩD r B₀)
    (w : Bp S → ℝ) (hw : landauWeightOfRate ρ w)
    (hScale : 4 * Real.log S.L ≤ ρ * RM) (hσ : |σ| ≤ 4)
    (hB₀ : 0 ≤ B₀) (hM : 0 ≤ M) (y : Bp S) (x : Fine) (hx : x ∈ block[y])
    (hSum : (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ρ) * dB S y p))) ≤ c)
    (f : Scalars) (hf : ∀ z, f z ∈ G.lieC)
    (hWeight : ∀ p z, z ∈ block[p] → w p * ‖f z‖ ≤ spacing[p]^σ * M) :
    w y * ‖PD[hG,V,ΩD] f x‖ ≤ (S.L : ℝ)^(4 : ℝ) * B₀ * c * spacing[y]^σ * M := by
  conv_rhs => rw [← add_zero σ]
  refine retained_landau_scalar_of_blocks hG (PD[hG,V,ΩD] ∘ₗ LinearMap.proj ()) w hw hScale hσ
    hB₀ hM y x hSum ?_ (fun (_ : Unit) => f) (fun _ => hf) (fun p _ => hWeight p)
  intro p fp A hA hfp hs hN
  rw [Real.rpow_zero, mul_one]
  exact retained_landau_projection_block_row hG hP hB₀ y p x hx (fp ()) hA (hfp ()) (hs ()) (hN ())

end

end CoreLean.WalkLocal
