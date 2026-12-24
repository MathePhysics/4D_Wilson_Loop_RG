module

public import CoreLean.SupW2
public import CoreLean.KindsBlockNorm0
public import CoreLean.WalkTA2
public import CoreLean.WalkW1Fields

@[expose] public section

/-! # The supremum bounds of a walk term and of its differences

BALABAN_CORE.tex, l. 9917 (proof of `lem:sup-walks`). Let `T` have field norms `N_{y'}(T) ≤ b𝔞_{y'}P(y')` at every point
of `𝐁`, with the profile `P(y') = Σ_z e^{-δd_ω(y', z)}s_z`. Then on the block of `y`
* `sup|T| ≤ b𝔞_y²P(y)` (`sup_id_le`, from `src_le_field`);
* `sup|a₀⁻¹D_μT| ≤ b𝔞_yP(y)` (`sup_fw_le`, from `src_Dfw_le_field`);
* `sup|a₀⁻¹D^*_μT| ≤ 6Le^{5δ}b𝔞_yP(y)` (`sup_bw_le`): the backward difference is bounded by the field norms at the
  points `y'` of the blocks of the sites `x − e_μ` (`src_Dbw_le`), which are within the distance `5` of `y` with
  `𝔞_{y'} ≤ 3L𝔞_y` (`nbr_facts`), and `d_ω(y, z) ≤ 5 + d_ω(y', z)` (`RWalk.dist_le_dF_add`).
The transport of the bond enters only where the difference of a walk term does not vanish, so at bonds of `□̃₀⁵` of its
first cube (`walkTerm_Dfw_ne_zero`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SmallFieldBlocks SFBounds
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The supremum on the block of `y` of a function with a bounded field norm.** -/
lemma sup_id_le (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (T : Fine → Mat) (y : Bp S) {R : ℝ}
    (hT : retainedBlockNorm U β (.field 1) (fun _ => T) y ≤ R) :
    (sourceKind (N := N) (S := S)).blk U T y ≤ vectorBlockSpacing S y.1 * R :=
  (src_le_field U β T y).trans (mul_le_mul_of_nonneg_left hT (vectorBlockSpacing_pos S y.1).le)

/-- **The supremum on the block of `y` of `a₀⁻¹D_μT`.** -/
lemma sup_fw_le (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (T : Fine → Mat) (y : Bp S) (μ : Fin 4) {R : ℝ}
    (hT : retainedBlockNorm U β (.field 1) (fun _ => T) y ≤ R) :
    (sourceKind (N := N) (S := S)).blk U ((((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • DfwM U μ T) y ≤ R := by
  have ha := SequenceAverages.a0_pos S
  rw [(sourceKind_isBlockNorm (N := N) (S := S)).smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ha]
  have h := src_Dfw_le_field U β T y μ
  change supSet (fun _ : Unit => DfwM U μ T) (blockOf y : Set Fine) ≤ _ at h
  calc (SequenceAverages.a0 S)⁻¹ * (sourceKind (N := N) (S := S)).blk U (DfwM U μ T) y
      ≤ (SequenceAverages.a0 S)⁻¹ * (SequenceAverages.a0 S * retainedBlockNorm U β (.field 1) (fun _ => T) y) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 ha.le)
    _ = retainedBlockNorm U β (.field 1) (fun _ => T) y := by field_simp
    _ ≤ R := hT

/-- **The supremum on the block of `y` of `a₀⁻¹D^*_μT`** by the profile of the field norms. -/
lemma sup_bw_le (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 5 * Real.log S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} (ω : RWalk hD RW)
    (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (T : Fine → Mat) (y : Bp S) (μ : Fin 4)
    {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ) (F : Finset (Bp S)) (s : Bp S → ℝ) (hs : ∀ z, 0 ≤ s z)
    (hT : ∀ y' : Bp S, retainedBlockNorm U β (.field 1) (fun _ => T) y' ≤
      b * vectorBlockSpacing S y'.1 * ∑ z ∈ F, Real.exp (-(δ * ω.dist y'.1 z.1)) * s z)
    (hAd : ∀ x ∈ blockOf y, Dfw 1 U μ T (x - unit _ μ) ≠ 0 → ∀ Z : Mat,
      ‖Ad (U.val ⟨x, μ, false⟩) Z‖ ≤ 2 * ‖Z‖) :
    (sourceKind (N := N) (S := S)).blk U ((((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • DbwM U μ T) y ≤
      6 * S.L * Real.exp (5 * δ) * b * vectorBlockSpacing S y.1 *
        ∑ z ∈ F, Real.exp (-(δ * ω.dist y.1 z.1)) * s z := by
  have ha := SequenceAverages.a0_pos S
  have hsp := vectorBlockSpacing_pos S y.1
  set P := ∑ z ∈ F, Real.exp (-(δ * ω.dist y.1 z.1)) * s z with hP
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (hs z)
  set M := 3 * S.L * Real.exp (5 * δ) * b * vectorBlockSpacing S y.1 * P with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hN : ∀ x ∈ blockOf y, retainedBlockNorm U β (.field 1) (fun _ => T) (bcB S (x - unit _ μ)) ≤ M := by
    intro x hx
    obtain ⟨hd, hspy⟩ := nbr_facts hRM hlog hx μ
    set y' := bcB S (x - unit _ μ)
    refine (hT y').trans ?_
    have hprof : ∑ z ∈ F, Real.exp (-(δ * ω.dist y'.1 z.1)) * s z ≤ Real.exp (5 * δ) * P := by
      rw [hP, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hs z)
      have h1 := RWalk.dist_le_dF_add ω y.1 y'.1 z.1
      nlinarith
    have hsp' : 0 ≤ vectorBlockSpacing S y'.1 := (vectorBlockSpacing_pos S y'.1).le
    calc b * vectorBlockSpacing S y'.1 * ∑ z ∈ F, Real.exp (-(δ * ω.dist y'.1 z.1)) * s z
        ≤ b * (3 * S.L * vectorBlockSpacing S y.1) * (Real.exp (5 * δ) * P) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hspy hb) hprof
            (Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (hs z)) (by positivity)
      _ = M := by rw [hMdef]; ring
  have h := src_Dbw_le U β T y μ hM0 hAd hN
  change supSet (fun _ : Unit => DbwM U μ T) (blockOf y : Set Fine) ≤ _ at h
  rw [(sourceKind_isBlockNorm (N := N) (S := S)).smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ha]
  calc (SequenceAverages.a0 S)⁻¹ * (sourceKind (N := N) (S := S)).blk U (DbwM U μ T) y
      ≤ (SequenceAverages.a0 S)⁻¹ * (2 * SequenceAverages.a0 S * M) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 ha.le)
    _ = 6 * S.L * Real.exp (5 * δ) * b * vectorBlockSpacing S y.1 * P := by
        rw [hMdef]; field_simp; ring

variable (hM hR) in
/-- **Where the forward difference of a walk term at `x − e_μ` does not vanish, the bond `(x − e_μ, x)` lies in `□̃⁵`
of the first cube.** -/
lemma walkTerm_Dfw_ne_zero {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (hM₃ : 3 ≤ S.mM)
    (U : Config N (SequenceAverages.N0 S)) (Δ : Module.End ℂ (Fine → Mat))
    (G : Cube S hM hR → Module.End ℂ (Fine → Mat)) (q : Cube S hM hR) (l : List (Cube S hM hR)) (c : ℂ)
    (f : Fine → Mat) (μ : Fin 4) {x : Fine}
    (h : Dfw 1 U μ ((c • WalksG.walkTerm Δ (hCDir (N := N) S hM hR hD) G q l) f) (x - unit _ μ) ≠ 0) :
    x - unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 ∧ x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 := by
  set T := ((c • WalksG.walkTerm Δ (hCDir (N := N) S hM hR hD) G q l : Module.End ℂ (Fine → Mat)) f) with hT
  have hval : ∀ z, hWDir S hM hR hD q z = 0 → T z = 0 := fun z hz => by
    rw [hT, LinearMap.smul_apply, walkTerm_eq_first_mul, Pi.smul_apply, Module.End.mul_apply]
    change c • ((hWDir S hM hR hD q z : ℂ) • (_ : Mat)) = 0
    rw [hz, Complex.ofReal_zero, zero_smul, smul_zero]
  have hxe : x - unit _ μ + unit _ μ = x := sub_add_cancel x _
  have hD1 : Blocks.dinf (x - unit _ μ) x ≤ 1 := dinf_sub_unit x μ
  have hD2 : Blocks.dinf x (x - unit _ μ) ≤ 1 := by
    have := dinf_sub_unit x μ
    rwa [Blocks.dinf_comm] at this
  by_cases h1 : hWDir S hM hR hD q x = 0
  · by_cases h2 : hWDir S hM hR hD q (x - unit _ μ) = 0
    · exfalso
      apply h
      simp only [Dfw, inv_one, one_smul, hxe, hval x h1, hval _ h2, Ad, mul_zero, zero_mul, sub_zero]
    · exact ⟨cutoff_bonds_tcube hM hR hD hM₃ q h2 (by rw [SFBounds.dinf_self'' S]; omega),
        cutoff_bonds_tcube hM hR hD hM₃ q h2 hD2⟩
  · exact ⟨cutoff_bonds_tcube hM hR hD hM₃ q h1 hD1,
      cutoff_bonds_tcube hM hR hD hM₃ q h1 (by rw [SFBounds.dinf_self'' S]; omega)⟩

end CoreLean.WalkFamilies
