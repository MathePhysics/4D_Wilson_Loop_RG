module

public import CoreLean.TW8
public import CoreLean.SupW15

@[expose] public section

/-! # `lem:transposed-walks`(ii): the block norm of a transposed walk term of length `0` with the identity source

BALABAN_CORE.tex, proof of `lem:transposed-walks`(ii), the operator (b) (l. 10140): as `terminal_stage` for the source
`D^*_{𝐔}k`, with the identity source. The values of the block pieces at the frame are bounded by `input_id_profile`
(at the frame `V` itself, a `CubeFrame` by the data of the cubes), with `a_w² ≤ L⁴a_y²` for the blocks `w` near `y`
(`near_points`), and the Hölder norms of the cut-up pieces by `terminal_hold_id`; `divKind_zero_psi_zero_le` gives the
bound with the factor `a₀⁻¹a_y` (the factor `a₀²` of the term makes it `a₀a_y`).
* `terminal_stage_id`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **The transposed walks of length `0` with the identity source**:
`blk(0, c·h_□G'_□h_□k, 0)_y ≤ a₀⁻¹a_y‖c‖K_tΣ_{z ∈ □}e^{-ρd(y,z)}[k]_z`, `ρ = (7/8)δ_sf`,
`K_t = J L⁴E + 96L²(K L⁴E + 257J L⁴E)`, `J = max(0, C_val)L²`, `E = e^{8ρL³}`. -/
theorem terminal_stage_id (hLT : 10 < S.L ^ S.mT) (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U V : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) (hΩ : ∀ x : Fine, S.ef x ∈ ΩD)
    {α C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (q : Cube S hM hR)
    (hUV : ∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → U μ x = V μ x)
    (hData : RetainedScalarWalkData S hM hR hme heM hD V α) (hVT : ∀ y : Bp S, VectorBlockTransports S V y 2)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : scalarTransposeTerminalHolderCoeffId S N (dsf0 S) α β C₁ (2 ^ 15 * (S.L : ℝ) ^ 2) 1 ≤ K)
    (c : ℂ) (k : Fine → Mat) (y : Bp S) :
    let ρ := 7 / 8 * dsf0 S
    let E := Real.exp (ρ * (8 * (S.L : ℝ) ^ 3))
    (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)),
        c • (hCDir (N := N) S hM hR hD q * cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
          (scalarCubeOp hM hR hme heM hD U q) * hCDir (N := N) S hM hR hD q) k,
        (0 : Form1 N (SequenceAverages.N0 S))) y ≤
      (SequenceAverages.a0 S)⁻¹ * aB S y * (‖c‖ * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 * E + 96 * (S.L : ℝ) ^ 2 *
        (K * (S.L : ℝ) ^ 4 * E + 257 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 * E)))) *
        ∑ z ∈ ptsB hM hR q, Real.exp (-(ρ * S.dF y.1 z.1)) * nrmB S k z := by
  intro ρ E
  have hds := dsf0_pos S
  have hρ : 0 ≤ ρ := by positivity
  have hρδ : ρ ≤ dsf0 S := by dsimp only [ρ]; linarith
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  rw [input_factor_eq_id hM hR hme heM hD U V hM₃ hm he hR₀ hwide q hUV k]
  set T := hCDir (N := N) S hM hR hD q * cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD V q) * hCDir (N := N) S hM hR hD q with hT
  set Sk := ∑ z ∈ ptsB hM hR q, Real.exp (-(ρ * S.dF y.1 z.1)) * nrmB S k z with hSk
  have hSk0 : 0 ≤ Sk := Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
  have hE0' : 0 ≤ E := (Real.exp_pos _).le
  have hJv : 0 ≤ max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 := mul_nonneg (le_max_left _ _) (by positivity)
  have hRhs : 0 ≤ (SequenceAverages.a0 S)⁻¹ * aB S y * (‖c‖ * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 * E +
      96 * (S.L : ℝ) ^ 2 * (K * (S.L : ℝ) ^ 4 * E + 257 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 * E)))) * Sk := by
    have := (SequenceAverages.a0_pos S).le
    have := (aB_pos S y).le
    have h1 : 0 ≤ max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 * E := mul_nonneg (mul_nonneg hJv (by positivity)) hE0'
    have h2 : 0 ≤ K * (S.L : ℝ) ^ 4 * E := mul_nonneg (mul_nonneg hK0 (by positivity)) hE0'
    positivity
  set ψ : Fine → Mat := c • T k with hψ
  by_cases hnear : ∃ x2, Blocks.dinf x2 y.1 ≤ S.L ^ S.toDomSeq.sc y.1 ∧ hWDir S hM hR hD q x2 ≠ 0
  swap
  · push_neg at hnear
    refine (divKind_psi_vanish U β y ψ fun x hx => ?_).trans hRhs
    change c • T k x = 0
    have : T k x = 0 := by
      change (hWDir S hM hR hD q x : ℂ) • (_ : Mat) = 0
      rw [hnear x hx.le, Complex.ofReal_zero, zero_smul]
    rw [this, smul_zero]
  obtain ⟨x2, hx2, h0⟩ := hnear
  have hqD : (toDomainsDirichlet S hM hR hD).InD q := by
    by_contra h
    exact h0 (by simp [hWDir, Domains.hpu, h])
  have hqt := inD_of_inDdir S hM hR hD hqD
  have hball : ∀ x, Blocks.dinf x y.1 ≤ S.L ^ S.toDomSeq.sc y.1 →
      x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 := by
    intro x hx
    have hpow : (0 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by positivity
    have hd := near_of_close hM hR hqt hM₃ (y' := y.1) (x2 := x2) (x' := x2) (by exact_mod_cast hx2)
      (by rw [dinf_self'' S]; omega) (dir_cutoff_ne_zero hM hR hD h0) (p := x)
      (by have : (Blocks.dinf x y.1 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by exact_mod_cast hx
          linarith)
    change dist (S.ef x) (cubeC hM hR (q := q)) ≤ ((5 : ℕ) + 1 : ℝ) * sM S q.1
    have := sM_pos (S := S) q.1
    push_cast
    linarith
  rw [divKind_congr hLT y (fun μ x h1 h2 => hUV μ x (hball x h1) (hball _ h2)) β]
  have hdec := input_decomp_id hme heM hD V q k
  -- the shifts of the scales and of the exponentials from the points near `y`
  have hshift : ∀ (w : Bp S) (z0 : Fine), Blocks.dinf z0 y.1 < S.L ^ S.toDomSeq.sc y.1 →
      Blocks.dinf z0 w.1 < S.L ^ S.toDomSeq.sc w.1 → ∀ z : Bp S,
      (S.L : ℝ) ^ S.toDomSeq.sc w.1 * Real.exp (-(ρ * S.dF w.1 z.1)) ≤
        (S.L : ℝ) ^ 2 * aB S y * (E * Real.exp (-(ρ * S.dF y.1 z.1))) := by
    intro w z0 h1 h2 z
    obtain ⟨hdyw, -, hj⟩ := near_points hRM3 h1 h2
    have hsc : (S.L : ℝ) ^ S.toDomSeq.sc w.1 ≤ (S.L : ℝ) ^ 2 * aB S y := by
      simp only [aB]; rw [← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
    have hsh := exp_shift (S := S) ρ hρ y.1 w.1 z.1
    have hE : Real.exp (ρ * S.dF y.1 w.1) ≤ E := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hdyw hρ)
    exact mul_le_mul hsc (hsh.trans (mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le)) (Real.exp_pos _).le
      (mul_nonneg (by positivity) (aB_pos S y).le)
  have hshift2 : ∀ (w : Bp S) (z0 : Fine), Blocks.dinf z0 y.1 < S.L ^ S.toDomSeq.sc y.1 →
      Blocks.dinf z0 w.1 < S.L ^ S.toDomSeq.sc w.1 → ∀ z : Bp S,
      aB S w ^ 2 * Real.exp (-(ρ * S.dF w.1 z.1)) ≤
        (S.L : ℝ) ^ 4 * aB S y ^ 2 * (E * Real.exp (-(ρ * S.dF y.1 z.1))) := by
    intro w z0 h1 h2 z
    obtain ⟨hdyw, -, hj⟩ := near_points hRM3 h1 h2
    have hsc : aB S w ≤ (S.L : ℝ) ^ 2 * aB S y := by
      simp only [aB]; rw [← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
    have hsc2 : aB S w ^ 2 ≤ (S.L : ℝ) ^ 4 * aB S y ^ 2 := by
      calc aB S w ^ 2 ≤ ((S.L : ℝ) ^ 2 * aB S y) ^ 2 := pow_le_pow_left₀ (aB_pos S w).le hsc 2
        _ = _ := by ring
    have hsh := exp_shift (S := S) ρ hρ y.1 w.1 z.1
    have hE : Real.exp (ρ * S.dF y.1 w.1) ≤ E := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hdyw hρ)
    exact mul_le_mul hsc2 (hsh.trans (mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le)) (Real.exp_pos _).le
      (mul_nonneg (by positivity) (pow_nonneg (aB_pos S y).le 2))
  have hfV : CubeFrame hM hR hme heM hD V α q := ⟨V, fun _ _ _ _ => rfl, fun r hr => by
    obtain ⟨-, -, F, -⟩ := hData.cubes r hr
    exact ⟨F⟩⟩
  have hρe : (7 / 8 * dsf0 S : ℝ) = ρ := rfl
  have hA1 : ∀ x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 →
      ‖ψ x‖ ≤ ‖c‖ * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 * E * aB S y ^ 2 * Sk) := by
    intro x hx
    let w : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have hxw : x ∈ Blk S.toDomSeq (S.toDomSeq.sc w.1) w.1 := mem_blk_bc S x
    have hxw' : Blocks.dinf x w.1 < S.L ^ S.toDomSeq.sc w.1 := by exact_mod_cast SFBounds.dinf_lt_of_blk S hxw
    change ‖c • T k x‖ ≤ _
    rw [norm_smul, hdec, Finset.sum_apply]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
    rw [hSk, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have hin := input_id_profile hme heM V hM₃ hm he hR₀ hD hwide hC₁ hLip hC₂ hSecond q hfV k w z
    refine (norm_le_nrmB _ w hxw).trans ?_
    by_cases hwq : w ∈ ptsB hM hR q
    · refine (hin.2 w hwq).trans ?_
      rw [S.dF_self w.1, mul_zero, Real.exp_zero, mul_one, S.dF_comm z.1 w.1, hρe]
      have hs := hshift2 w x hx hxw' z
      have hn := nrmB_nonneg (S := S) k z
      have key := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hJv) hn
      calc max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * aB S w ^ 2 * Real.exp (-(ρ * S.dF w.1 z.1)) * nrmB S k z
          = max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (aB S w ^ 2 * Real.exp (-(ρ * S.dF w.1 z.1))) * nrmB S k z := by ring
        _ ≤ _ := key
        _ = _ := by ring
    · rw [hin.1 w hwq]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hJv (by positivity)) hE0') (pow_nonneg (aB_pos S y).le 2))
        (mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _))
  have hA2 : ∀ p : Bp S, (∃ z, Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1 ∧
      Blocks.dinf z p.1 < S.L ^ S.toDomSeq.sc p.1) → holderNorm S.L (S.toDomSeq.sc p.1) V β
        (fun (_ : Unit) x => ((determiningCutoff p x : ℝ) : ℂ) • ψ x) ≤
        ‖c‖ * (K * (S.L : ℝ) ^ 4 * E * aB S y ^ 2 * Sk) := by
    rintro p ⟨z0, hz0y, hz0p⟩
    have e1 : (fun (_ : Unit) x => ((determiningCutoff p x : ℝ) : ℂ) • ψ x) =
        fun (_ : Unit) x => c • ∑ z ∈ ptsB hM hR q,
          ((determiningCutoff p x : ℝ) : ℂ) • T (blockPiece k z) x := by
      funext _ x
      change _ • (c • T k x) = _
      rw [hdec, Finset.sum_apply, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    rw [e1]
    refine (holderNorm_const_smul_le V _ β c _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (SFBounds.holderNorm_sum_le S (ptsB hM hR q) _).trans ?_
    rw [hSk, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    refine (terminal_hold_id hM hR hme heM hD V V hM₃ hm he hR₀ hwide hΩ hLT hC₁ hLip q (fun _ _ _ _ => rfl)
      hData hβ₀ hβ₁ hK0 hK z (blockPiece k z) (fun x hx => blockPiece_of_not_mem k z hx)
      (nrmB_nonneg _ _) (norm_blockPiece_le k z) p).trans ?_
    have hs := hshift2 p z0 hz0y hz0p z
    have hδρ : Real.exp (-(dsf0 S * S.dF p.1 z.1)) ≤ Real.exp (-(ρ * S.dF p.1 z.1)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hρδ (S.dF_nonneg _ _)))
    have hn := nrmB_nonneg (S := S) k z
    have hap : ((S.L : ℝ) ^ S.toDomSeq.sc p.1) ^ 2 = aB S p ^ 2 := rfl
    have hLp : 0 ≤ aB S p ^ 2 := pow_nonneg (aB_pos S p).le 2
    rw [hap]
    calc K * aB S p ^ 2 * Real.exp (-(dsf0 S * S.dF p.1 z.1)) * nrmB S k z
        = K * (aB S p ^ 2 * Real.exp (-(dsf0 S * S.dF p.1 z.1))) * nrmB S k z := by ring
      _ ≤ K * (aB S p ^ 2 * Real.exp (-(ρ * S.dF p.1 z.1))) * nrmB S k z :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδρ hLp) hK0) hn
      _ ≤ K * ((S.L : ℝ) ^ 4 * aB S y ^ 2 * (E * Real.exp (-(ρ * S.dF y.1 z.1)))) * nrmB S k z :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hK0) hn
      _ = _ := by ring
  have hTr := ball_transport hLT y (hVT y)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have haB0 := (aB_pos S y).le
  have hA10 : 0 ≤ ‖c‖ * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 * E * aB S y ^ 2 * Sk) :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hJv (by positivity)) hE0)
      (pow_nonneg haB0 2)) hSk0)
  have hA20 : 0 ≤ ‖c‖ * (K * (S.L : ℝ) ^ 4 * E * aB S y ^ 2 * Sk) :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK0 (by positivity)) hE0)
      (pow_nonneg haB0 2)) hSk0)
  have h := divKind_zero_psi_zero_le hData.region_size V hβ₀.le hβ₁.le y ψ
    (A₁ := ‖c‖ * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 * E * aB S y ^ 2 * Sk))
    (A₂ := ‖c‖ * (K * (S.L : ℝ) ^ 4 * E * aB S y ^ 2 * Sk))
    (Γ := 2 ^ 8) hA10 hA20 (by positivity) hA1 hA2 hTr
  refine h.trans (le_of_eq ?_)
  have ha0 := (SequenceAverages.a0_pos S).ne'
  have haB := (aB_pos S y).ne'
  field_simp
  ring

end CoreLean.WalkFamilies
