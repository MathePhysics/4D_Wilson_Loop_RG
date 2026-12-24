module

public import CoreLean.SupW1
public import CoreLean.WalkVectorDirichletHolderValue
public import CoreLean.WalkUnitsL2WDD
public import CoreLean.WalkDomDiffGlue
public import CoreLean.CurrentRemainder

@[expose] public section

/-! # The backward differences in the supremum norm

BALABAN_CORE.tex, l. 9917 (proof of `lem:sup-walks`). The backward lattice difference at `x` is minus the transport by
the bond `(x, -e_μ)` of the forward difference at `x − e_μ` (`Dbw_eq_neg_Ad_Dfw`). The forward difference at a site of
the block of `y'` is at most `a₀N_{y'}` (`Dfw_pt_le_field`), and the transport of a bond at a site of the block of `y`
at most doubles the norms where the transports of that block do (`Ad_bond_le_of_transports`). So the supremum of the
backward difference on the block of `y` is at most `2a₀` times the field norms at the points `y'` whose blocks contain
the sites `x − e_μ` (`src_Dbw_le`). These points are within the distance `5` of `y` and their spacing is at most
`3L` times that of `y` (`nbr_facts`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The point of `𝐁` of the block containing a site. -/
noncomputable def bcB (S : SeqDom) (x : Site (SequenceAverages.N0 S)) : Bp S := ⟨bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩

lemma mem_blockOf_bcB (x : Fine) : x ∈ blockOf (bcB S x) := SFBounds.mem_blk_bc S x

/-- **The forward lattice difference at a site of the block of `y` is at most `a₀N_y`.** -/
lemma Dfw_pt_le_field (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (u : Fine → Mat) (y : Bp S) (μ : Fin 4)
    {z : Fine} (hz : z ∈ blockOf y) :
    ‖Dfw 1 U μ u z‖ ≤ SequenceAverages.a0 S * retainedBlockNorm U β (.field 1) (fun _ => u) y := by
  have ha := SequenceAverages.a0_pos S
  have hb := blk_field_le U β (fun _ : Fin 1 => u) y hz
  have hsc : Dfw 1 U μ u z = ((SequenceAverages.a0 S : ℝ) : ℂ) • Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U μ u z := by
    rw [Dfw_scale ((SequenceAverages.a0 S : ℝ) : ℂ) U μ u, Pi.smul_apply, smul_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne'), one_smul]
  have hcomp : ‖Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U μ u z‖ ≤
      ‖fun j : Fin 1 × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2 ((fun _ : Fin 1 => u) j.1) z‖ :=
    norm_le_pi_norm (fun j : Fin 1 × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2 u z) (0, μ)
  have h0 : 0 ≤ (SequenceAverages.a0 S * aB S y)⁻¹ * ‖fun _ : Fin 1 => u z‖ :=
    mul_nonneg (inv_nonneg.2 (mul_pos ha (pow_pos (by exact_mod_cast S.Lpos) _)).le) (norm_nonneg _)
  rw [hsc, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left (by linarith) ha.le

/-- **The transport of a bond at a site of the block of `y` at most doubles the norms** where the transports of the
block do. -/
lemma Ad_bond_le_of_transports (V : Config N (SequenceAverages.N0 S)) {y : Bp S}
    (hVT : VectorBlockTransports S V y 2) {x : Fine} (hx : x ∈ blockOf y) (μ : Fin 4) (Z : Mat) :
    ‖Ad (V.val ⟨x, μ, false⟩) Z‖ ≤ 2 * ‖Z‖ := by
  let b : Bond (SequenceAverages.N0 S) := ⟨x, μ, false⟩
  have hK : 1 ≤ S.L ^ S.toDomSeq.sc y.1 := pow_pos S.Lpos _
  have hNear : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 := by
    exact_mod_cast SFBounds.dinf_lt_of_blk S hx
  have hPath : Transports.IsPath x [b] := by simp [Transports.IsPath, b]
  have hn := hVT x [b] (Or.inl hNear) hPath (by simpa only [List.length_singleton] using hK) Z
  have hHol : V.hol [b] = V.val b := by simp [Config.hol]
  rwa [hHol] at hn

/-- **The supremum of a backward lattice difference on the block of `y`** is at most `2a₀M` when the transports of
the bonds at most double the norms where the forward difference does not vanish, and the field norms at the points of
the blocks of the sites `x − e_μ` are at most `M`. -/
lemma src_Dbw_le (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (u : Fine → Mat) (y : Bp S) (μ : Fin 4)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hAd : ∀ x ∈ blockOf y, Dfw 1 U μ u (x - unit _ μ) ≠ 0 → ∀ Z : Mat,
      ‖Ad (U.val ⟨x, μ, false⟩) Z‖ ≤ 2 * ‖Z‖)
    (hN : ∀ x ∈ blockOf y, retainedBlockNorm U β (.field 1) (fun _ => u) (bcB S (x - unit _ μ)) ≤ M) :
    supSet (fun _ : Unit => DbwM U μ u) (blockOf y : Set Fine) ≤ 2 * SequenceAverages.a0 S * M := by
  have ha := SequenceAverages.a0_pos S
  refine supSet_le_of _ _ (by positivity) fun x hx => ?_
  have hx' : x ∈ blockOf y := Finset.mem_coe.1 hx
  have h1 : ‖fun _ : Unit => DbwM U μ u x‖ = ‖Dbw 1 U μ u x‖ := by simp [DbwM]
  rw [h1, Dbw_eq_neg_Ad_Dfw, norm_neg]
  have hpt := Dfw_pt_le_field U β u (bcB S (x - unit _ μ)) μ (mem_blockOf_bcB (S := S) (x - unit _ μ))
  have hpt' : ‖Dfw 1 U μ u (x - unit _ μ)‖ ≤ SequenceAverages.a0 S * M :=
    hpt.trans (mul_le_mul_of_nonneg_left (hN x hx') ha.le)
  by_cases h0 : Dfw 1 U μ u (x - unit _ μ) = 0
  · rw [h0]
    simp [Ad]
    positivity
  · refine (hAd x hx' h0 _).trans ?_
    nlinarith [norm_nonneg (Dfw 1 U μ u (x - unit _ μ))]

/-- **The point of the block of `x − e_μ` is within the distance `5` of the point of the block of `x`, and its spacing
is at most `3L` times that of the latter.** -/
lemma nbr_facts (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 5 * Real.log S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {y : Bp S} {x : Fine} (hx : x ∈ blockOf y)
    (μ : Fin 4) :
    S.dF y.1 (bcB S (x - unit _ μ)).1 ≤ 5 ∧
      vectorBlockSpacing S (bcB S (x - unit _ μ)).1 ≤ 3 * S.L * vectorBlockSpacing S y.1 := by
  have hbx : bc S.toDomSeq x = y.1 := WalkLocal.bc_of_mem_blk S.toDomSeq y.2 hx
  have h1 : S.dF y.1 x ≤ 2 := by rw [← hbx, S.dF_comm]; exact SFBounds.dF_bc_le S x
  have h2 := (dF_nbr_le hRM x μ).2
  have h3 : S.dF (x - unit _ μ) (bcB S (x - unit _ μ)).1 ≤ 2 := SFBounds.dF_bc_le S (x - unit _ μ)
  have hd : S.dF y.1 (bcB S (x - unit _ μ)).1 ≤ 5 := by
    have t1 := S.dF_triangle y.1 x (bcB S (x - unit _ μ)).1
    have t2 := S.dF_triangle x (x - unit _ μ) (bcB S (x - unit _ μ)).1
    linarith
  refine ⟨hd, ?_⟩
  have hR := S.RMS_pos
  have hlog0 : 0 ≤ Real.log S.L := Real.log_nonneg (by exact_mod_cast S.Lpos)
  have hp := (pow_sc_le_dF S y.1 (bcB S (x - unit _ μ)).1).1
  have hexp : Real.exp (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * S.dF y.1 (bcB S (x - unit _ μ)).1) ≤ 3 := by
    have hq : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * S.dF y.1 (bcB S (x - unit _ μ)).1 ≤ 1 := by
      have hq0 : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) := div_nonneg hlog0 hR.le
      calc Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * S.dF y.1 (bcB S (x - unit _ μ)).1
          ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * 5 := mul_le_mul_of_nonneg_left hd hq0
        _ = 5 * Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by ring
        _ ≤ 1 := (div_le_one hR).2 hlog
    calc Real.exp _ ≤ Real.exp 1 := Real.exp_le_exp.2 hq
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hL : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  have hsp : ∀ z : Fine, vectorBlockSpacing S z = SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc z := fun z => rfl
  rw [hsp, hsp]
  have ha := (SequenceAverages.a0_pos S).le
  have hpow : (0 : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by positivity
  calc SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc (bcB S (x - unit _ μ)).1
      ≤ SequenceAverages.a0 S * (S.L * (S.L : ℝ) ^ S.toDomSeq.sc y.1 * 3) :=
        mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left hexp (by positivity))) ha
    _ = 3 * S.L * (SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc y.1) := by ring

end CoreLean.WalkFamilies
