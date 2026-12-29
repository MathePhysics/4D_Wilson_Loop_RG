module

public import CoreLean.WilsonLoop.Core.StepFieldTransport
public import CoreLean.LAFieldDecay
public import CoreLean.WilsonLoop.Core.DomSeqNearScales

/-!
# The covariant differences of a gauge field from the norms of the blocks

The norms `‖·‖_{y,β}` of the blocks are formed with the differences and the transports of a
configuration `𝐔 = e^{ia₀A'}U`.  This file bounds with them the covariant differences `∇_U H` which
are formed with the gauge field `U`, and their Hölder quotients, in the unit `a_j` of the block of a
site (Core, `BALABAN_CORE.tex`, the proofs of `lem:step-field-pairs` and of
`lem:boundary-field-first`, "The bound").

The form `A'` need not be small: `a_j‖A'‖ ≤ 1` and `a_j²‖∇_U A'‖ ≤ 1` suffice, as in
`lem:boundary-field-first`.  At a site this costs a constant only.  For the quotient of two sites at
a distance of at most `½ c a_j`, with a small number `c` which depends on `L` only, the estimate of
`lem:step-field-pairs` is made in the unit `c a_j`, in which `A'` and `∇_U A'` are small; and sites
at a larger distance are distant, so that the bound at the two sites is enough.  With `c = 1` and a
small form this is the estimate of `lem:step-field-pairs` itself.

## Main statements

* `norm_Ad_exp_sub_le_of_le_one`: `‖Ad_{e^{iX}}Z - Z‖ ≤ 8‖X‖‖Z‖` for `‖X‖ ≤ 1`.
* `norm_gradU_le_one_add_mul_of_yNorm`: the covariant differences of `U` at a site.
* `norm_gradU_sub_le_of_two_mul_d1_le`: the Hölder bound for near sites.
* `norm_gradU_sub_le_of_yNorm`: the Hölder bound for the sites within `a_j`, for `α ≤ 1`.

## References

* Core `lem:step-field-pairs`, `lem:boundary-field-first`, `eq:separation`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal Transports LatticePaths WalkFamilies
  SmallFieldBlocks

variable {N : ℕ} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- **The adjoint action of `e^{iX}`** (Core `eq:adjoint-lipschitz`) for `‖X‖ ≤ 1`:
`‖Ad_{e^{iX}}Z - Z‖ ≤ 8‖X‖‖Z‖`.  For `‖X‖ ≤ 1/32` upstream's `norm_Ad_exp_sub_le` has the constant
`6`. -/
theorem norm_Ad_exp_sub_le_of_le_one {X : Mat} (hX : ‖X‖ ≤ 1) (Z : Mat) :
    ‖Ad (expU (Complex.I • X)) Z - Z‖ ≤ 8 * ‖X‖ * ‖Z‖ := by
  have key (Y : Mat) (hY : ‖Y‖ = ‖X‖) : ‖NormedSpace.exp Y - 1‖ ≤ 2 * ‖X‖ := by
    have h := BakerCampbellHausdorff.norm_exp_sub_one_le ℂ Y
    rw [hY] at h
    exact h.trans (exp_sub_one_le_two_mul' (norm_nonneg X) hX)
  have h1 := key (Complex.I • X) (norm_I_smul X)
  have h2 := key (-(Complex.I • X)) (by rw [norm_neg, norm_I_smul])
  have h3 : ‖NormedSpace.exp (-(Complex.I • X))‖ ≤ 3 := by
    have := norm_add_le (NormedSpace.exp (-(Complex.I • X)) - 1) (1 : Mat)
    rw [sub_add_cancel] at this
    linarith only [this, h2, hX, norm_one_mat_le (N := N)]
  rw [Ad_expU, show NormedSpace.exp (Complex.I • X) * Z * NormedSpace.exp (-(Complex.I • X)) - Z =
    (NormedSpace.exp (Complex.I • X) - 1) * Z * NormedSpace.exp (-(Complex.I • X)) +
      Z * (NormedSpace.exp (-(Complex.I • X)) - 1) by noncomm_ring]
  calc _ ≤ ‖NormedSpace.exp (Complex.I • X) - 1‖ * ‖Z‖ * ‖NormedSpace.exp (-(Complex.I • X))‖ +
        ‖Z‖ * ‖NormedSpace.exp (-(Complex.I • X)) - 1‖ := (norm_add_le _ _).trans (add_le_add
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
          (norm_mul_le _ _))
    _ ≤ 2 * ‖X‖ * ‖Z‖ * 3 + ‖Z‖ * (2 * ‖X‖) := by gcongr
    _ = _ := by ring

/-- **`R M ≥ L` for the sequence of the fine lattice of a sequence of domains**, from
`L ≤ R L^{m_M}`: the hypothesis of `Blocks.DomSeq.sc_le_succ_of_dinf_le_pow`, by which a site
within the distance `a_j` of a site in a block of the scale `j` lies in a block of a scale of at
least `j - 1` (`eq:separation`). -/
theorem L_le_toDomSeq_RM (hRM : S.L ≤ S.R * S.L ^ S.mM) : (S.toDomSeq.L : ℝ) ≤ S.toDomSeq.RM := by
  simp only [toDomSeq_L, toDomSeq_RM]
  exact_mod_cast hRM

/-- The Hölder seminorm of a block in the unit of the block is at most the norm `‖·‖_{y,β}`. -/
theorem sq_mul_yMod_le_yNorm (V : Config N (SequenceAverages.N0 S)) (β : ℝ) (H : Forms) (x : Fine) :
    vectorBlockSpacing S x ^ 2 * yMod V β H (blkPt x) ≤ yNorm V β H (blkPt x) := by
  have h1 := blk_val_nonneg H (blkPt x)
  have h2 := blk_grad_nonneg V H (blkPt x)
  have hv : vectorBlockSpacing S (blkPt x).1 = vectorBlockSpacing S x := by
    rw [vectorBlockSpacing_eq_sp, vectorBlockSpacing_eq_sp, sc_bcB]
  have h0 := (vectorBlockSpacing_pos S x).le
  unfold yNorm
  rw [hv]
  linarith only [mul_nonneg h0 h1, mul_nonneg (sq_nonneg (vectorBlockSpacing S x)) h2]

/-- **The units of two near sites** (Core `eq:separation`): the unit of a site is at most `L` times
that of a site within this unit. -/
theorem vectorBlockSpacing_le_mul (hRM : S.L ≤ S.R * S.L ^ S.mM) {x z : Fine}
    (h : Blocks.dinf x z ≤ S.L ^ S.toDomSeq.sc x) :
    vectorBlockSpacing S x ≤ S.L * vectorBlockSpacing S z := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have h3 : S.toDomSeq.sc x ≤ S.toDomSeq.sc z + 1 :=
    S.toDomSeq.sc_le_succ_of_dinf_le_pow (L_le_toDomSeq_RM hRM) (by rwa [Blocks.dinf_comm])
  calc vectorBlockSpacing S x = a0 S * (S.L : ℝ) ^ S.toDomSeq.sc x := rfl
    _ ≤ a0 S * (S.L : ℝ) ^ (S.toDomSeq.sc z + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 h3) (a0_pos S).le
    _ = _ := by unfold vectorBlockSpacing; ring

/-- **The covariant differences of `U` at a site** (Core, the proof of `lem:step-field-pairs`, "The
difference of the two covariant differences"): if the norm of the block of `x`, formed with
`𝐔 = e^{ia₀A'}U`, is at most `h`, and `a_j‖A'(x)‖ ≤ α ≤ 1`, then
`a_j² ‖(∇_U H)(x)‖ ≤ (1 + 16α) h`. -/
theorem norm_gradU_le_one_add_mul_of_yNorm {U V : Config N (SequenceAverages.N0 S)} (A' H : Forms)
    {β h α : ℝ} {μ ν : Fin 4} {x : Fine} (hα : α ≤ 1)
    (hV : V μ x = expU (Complex.I • (((a0 S : ℝ) : ℂ) • A' μ x)) * U μ x)
    (hA : vectorBlockSpacing S x * ‖A' μ x‖ ≤ α) (hY : yNorm V β H (blkPt x) ≤ h) :
    vectorBlockSpacing S x ^ 2 * ‖Dfw (PairConcrete.aC S) U μ (H ν) x‖ ≤
      (1 + 16 * α) * h := by
  have hη := a0_pos S
  have hv := vectorBlockSpacing_pos S x
  have hLpos := S.Lpos
  have hηv : a0 S ≤ vectorBlockSpacing S x := by
    unfold vectorBlockSpacing
    exact le_mul_of_one_le_right hη.le (one_le_pow₀ (by exact_mod_cast hLpos))
  obtain ⟨h1, h2⟩ := site_le_yNorm V β H x
  have hH : vectorBlockSpacing S x * ‖H ν x‖ ≤ h :=
    ((mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i ↦ H i x) ν) hv.le).trans h1).trans hY
  have hf : vectorBlockSpacing S x ^ 2 * ‖Dfw (PairConcrete.aC S) V μ (H ν) x‖ ≤ h :=
    ((mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i : Fin 4 × Fin 4 ↦
      Dfw (PairConcrete.aC S) V i.1 (H i.2) x) (μ, ν)) (by positivity)).trans h2).trans hY
  set f : Mat := Dfw (PairConcrete.aC S) V μ (H ν) x with hfdef
  set W : Mat := H ν x + ((a0 S : ℝ) : ℂ) • f with hW
  have hWn : vectorBlockSpacing S x * ‖W‖ ≤ 2 * h := by
    have h3 : ‖W‖ ≤ ‖H ν x‖ + a0 S * ‖f‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
    have h4 : vectorBlockSpacing S x * (a0 S * ‖f‖) ≤ vectorBlockSpacing S x ^ 2 * ‖f‖ := by
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hηv (norm_nonneg _)) hv.le
    linarith only [mul_le_mul_of_nonneg_left h3 hv.le, h4, hH, hf]
  have hαη : ‖((a0 S : ℝ) : ℂ) • (-A' μ x)‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη, norm_neg]
    exact (mul_le_mul_of_nonneg_right hηv (norm_nonneg _)).trans (hA.trans hα)
  have e : Dfw (PairConcrete.aC S) U μ (H ν) x - f =
      (((a0 S : ℝ) : ℂ)⁻¹) • (Ad (expU (Complex.I • (((a0 S : ℝ) : ℂ) • (-A' μ x)))) W - W) :=
    dfw_sub_dfw_moved A' H hη μ ν x hV
  have h5 : ‖Dfw (PairConcrete.aC S) U μ (H ν) x - f‖ ≤ 8 * ‖A' μ x‖ * ‖W‖ := by
    rw [e, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη,
      inv_mul_le_iff₀ hη]
    refine (norm_Ad_exp_sub_le_of_le_one hαη W).trans_eq ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη, norm_neg]
    ring
  have h6 := norm_le_norm_add_norm_sub' (Dfw (PairConcrete.aC S) U μ (H ν) x) f
  have hα0 : 0 ≤ α := (by positivity : 0 ≤ vectorBlockSpacing S x * ‖A' μ x‖).trans hA
  have h7 : vectorBlockSpacing S x ^ 2 * (8 * ‖A' μ x‖ * ‖W‖) ≤ 8 * (α * (2 * h)) := by
    calc _ = 8 * ((vectorBlockSpacing S x * ‖A' μ x‖) * (vectorBlockSpacing S x * ‖W‖)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hA hWn (by positivity) hα0) (by norm_num)
  have h9 := mul_le_mul_of_nonneg_left (h6.trans (add_le_add le_rfl h5))
    (sq_nonneg (vectorBlockSpacing S x))
  linarith only [h7, h9, hf]

/-- **The Hölder bound for near sites** (Core, the proof of `lem:step-field-pairs`), in the unit
`a_j` of the block of `x`, for a form `A'` of any size: if `a_i‖A'‖` and `a_i²‖∇_U A'‖` are at most
`α` in the units of the sites of `X`, and `c ≤ 1` is so small that `50 L²cα ≤ 1`, then for
`|x - x'|₁ ≤ ½ c a_j`,
`a_j² ‖Ad_{U(γ)}(∇_U H)(x') - (∇_U H)(x)‖ ≤ 10 c⁻² h (|x - x'|₁/a_j)^β`.  This is
`norm_gradU_sub_le_of_moved` in the unit `c a_j`, in which `A'` is small. -/
theorem norm_gradU_sub_le_of_two_mul_d1_le (hL : 2 ≤ S.L) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {U V : Config N (SequenceAverages.N0 S)} (hU : U.IsGaugeField) (A' H : Forms) {X : Set Fine}
    {β h α c : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hα : 50 * (S.L : ℝ) ^ 2 * c * α ≤ 1)
    (hV : ∀ μ y, y ∈ X → y + unit _ μ ∈ X →
      V μ y = expU (Complex.I • (((a0 S : ℝ) : ℂ) • A' μ y)) * U μ y)
    (hA1 : ∀ μ y, y ∈ X → y + unit _ μ ∈ X → vectorBlockSpacing S y * ‖A' μ y‖ ≤ α)
    (hA2 : ∀ μ κ y, y ∈ X → y + unit _ κ ∈ X → y + unit _ μ ∈ X → y + unit _ κ + unit _ μ ∈ X →
      vectorBlockSpacing S y ^ 2 * ‖Dfw (PairConcrete.aC S) U κ (A' μ) y‖ ≤ α)
    {μ ν : Fin 4} {x x' : Fine} {γ : List (Bond (SequenceAverages.N0 S))}
    (hx : x ∈ X) (hxe : x + unit _ μ ∈ X) (hne : x ≠ x') (hγ : IsShortest x x' γ)
    (hd : 2 * (Blocks.d1 x x' : ℝ) ≤ c * (S.L : ℝ) ^ S.toDomSeq.sc x)
    (hγX : ∀ b ∈ γ, b.site ∈ X ∧ b.plus ∈ X ∧ b.site + unit _ μ ∈ X ∧ b.plus + unit _ μ ∈ X)
    (hY : yNorm V β H (blkPt x) ≤ h) :
    vectorBlockSpacing S x ^ 2 * ‖Ad (U.hol γ) (Dfw (PairConcrete.aC S) U μ (H ν) x') -
      Dfw (PairConcrete.aC S) U μ (H ν) x‖ ≤
        10 * h / c ^ 2 * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc x) ^ β := by
  have hη := a0_pos S
  have hv := vectorBlockSpacing_pos S x
  have hα0 : 0 ≤ α := (by positivity : 0 ≤ vectorBlockSpacing S x * ‖A' μ x‖).trans
    (hA1 μ x hx hxe)
  have hLpos := S.Lpos
  have hL2 : (2 : ℝ) ≤ S.L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ S.L := by linarith only [hL2]
  set j := S.toDomSeq.sc x with hj
  have hva : vectorBlockSpacing S x = a0 S * (S.L : ℝ) ^ j := rfl
  have hhalf : 2 * Blocks.half S.L j + 1 = S.L ^ j := Blocks.two_half_add_one S.L_odd j
  have hγne : γ ≠ [] := by
    rintro rfl
    exact hne hγ.2.1
  have hdpos : 1 ≤ Blocks.d1 x x' := by rw [← hγ.2.2]; exact List.length_pos_iff.2 hγne
  have hdL : 2 * Blocks.d1 x x' ≤ S.L ^ j := by
    have : c * (S.L : ℝ) ^ j ≤ (S.L : ℝ) ^ j := mul_le_of_le_one_left (by positivity) hc1
    exact_mod_cast hd.trans this
  have hηv : a0 S ≤ c * vectorBlockSpacing S x := by
    have h1 : (1 : ℝ) ≤ Blocks.d1 x x' := by exact_mod_cast hdpos
    calc a0 S = a0 S * 1 := (mul_one _).symm
      _ ≤ a0 S * (c * (S.L : ℝ) ^ j) := mul_le_mul_of_nonneg_left (by linarith only [hd, h1]) hη.le
      _ = _ := by rw [hva]; ring
  obtain ⟨h1, h2⟩ := site_le_yNorm V β H x
  have hH : ∀ ν, vectorBlockSpacing S x * ‖H ν x‖ ≤ h := fun ν ↦
    ((mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i ↦ H i x) ν) hv.le).trans h1).trans hY
  have hf : ∀ κ ν, vectorBlockSpacing S x ^ 2 * ‖Dfw (PairConcrete.aC S) V κ (H ν) x‖ ≤ h :=
    fun κ ν ↦ ((mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i : Fin 4 × Fin 4 ↦
      Dfw (PairConcrete.aC S) V i.1 (H i.2) x) (κ, ν)) (by positivity)).trans h2).trans hY
  have hh : 0 ≤ h := (yNorm_nonneg V β H (blkPt x)).trans hY
  -- the sites near `x` and their scales
  set X' : Set Fine := {z | z ∈ X ∧ Blocks.d1 x z ≤ S.L ^ j} with hX'
  have hscale : ∀ z ∈ X', vectorBlockSpacing S x ≤ S.L * vectorBlockSpacing S z := fun z hz ↦
    vectorBlockSpacing_le_mul hRM ((Blocks.dinf_le_d1 _ _).trans hz.2)
  have hstep : ∀ (z : Fine) (κ : Fin 4), Blocks.d1 z (z + unit _ κ) ≤ 1 := fun z κ ↦ by
    have := d1_pend_le (s := z) (γ := [⟨z, κ, true⟩]) ⟨rfl, trivial⟩
    simpa [pend, Bond.plus] using this
  have hpts : ∀ b ∈ γ, Blocks.d1 x b.site ≤ Blocks.d1 x x' ∧ Blocks.d1 x b.plus ≤ Blocks.d1 x x' :=
    fun b hb ↦ by
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hb
      have hP := isPath_append.1 hγ.1
      have hlen := hγ.2.2
      simp only [List.length_append, List.length_cons] at hlen
      have h3 := d1_pend_le hP.1
      have h4 := d1_pend_le (s := x) (γ := l₁ ++ [b]) (isPath_append.2 ⟨hP.1, hP.2.1, trivial⟩)
      rw [pend_append] at h4
      simp only [pend, List.length_append, List.length_singleton] at h4
      rw [← hP.2.1] at h3
      omega
  have hnear : ∀ z, Blocks.d1 x z ≤ Blocks.d1 x x' → ∀ κ, Blocks.d1 x (z + unit _ κ) ≤ S.L ^ j :=
    fun z hz κ ↦ by
      have h3 := d1_triangle x z (z + unit _ κ)
      have h4 := hstep z κ
      omega
  have hnear' : ∀ z, Blocks.d1 x z ≤ Blocks.d1 x x' → Blocks.d1 x z ≤ S.L ^ j :=
    fun z hz ↦ by omega
  have hγX' : ∀ b ∈ γ, b.site ∈ X' ∧ b.plus ∈ X' ∧ b.site + unit _ μ ∈ X' ∧
      b.plus + unit _ μ ∈ X' := fun b hb ↦ by
      obtain ⟨g1, g2, g3, g4⟩ := hγX b hb
      obtain ⟨d1, d2⟩ := hpts b hb
      exact ⟨⟨g1, hnear' _ d1⟩, ⟨g2, hnear' _ d2⟩, ⟨g3, hnear _ d1 μ⟩, ⟨g4, hnear _ d2 μ⟩⟩
  have hd0 : Blocks.d1 x x = 0 := d1_self x
  have hxX' : x ∈ X' := ⟨hx, by rw [hd0]; exact Nat.zero_le _⟩
  have hxeX' : x + unit _ μ ∈ X' := ⟨hxe, hnear x (by rw [hd0]; exact Nat.zero_le _) μ⟩
  -- the sizes of `A'` in the unit `c a_j`
  have hLα : c * ((S.L : ℝ) ^ 2 * α) ≤ 1 / 50 := by linarith only [hα]
  have hα₁ : c * (S.L * α) ≤ 1 / 100 := by
    have h3 : 2 * (c * (S.L * α)) ≤ S.L * (c * (S.L * α)) :=
      mul_le_mul_of_nonneg_right hL2 (by positivity)
    linarith only [h3, hLα, show (S.L : ℝ) * (c * (S.L * α)) = c * (S.L ^ 2 * α) by ring]
  have hα₂ : c ^ 2 * ((S.L : ℝ) ^ 2 * α) ≤ 1 / 50 := by
    refine le_trans ?_ hLα
    rw [sq, mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hc1
  have hc2 : c ^ 2 ≤ c := by rw [sq]; exact mul_le_of_le_one_left hc0.le hc1
  have hratio : ∀ m : ℕ, a0 S * m / vectorBlockSpacing S x = (m : ℝ) / (S.L : ℝ) ^ j := fun m ↦ by
    rw [hva]; field_simp
  have hd' : (γ.length : ℝ) = Blocks.d1 x x' := by exact_mod_cast hγ.2.2
  have key := norm_gradU_sub_le_of_moved (β := β) (a := c * vectorBlockSpacing S x) (h := c * h)
    (α₁ := c * (S.L * α)) (α₂ := c ^ 2 * (S.L ^ 2 * α)) (μ := μ)
    (ν := ν) (x := x) (γ := γ) hU A' H (X := X') (fun μ y h3 h4 ↦ hV μ y h3.1 h4.1) hη hηv
    (by positivity) hβ0 hβ1 (by positivity) hα₁ (by positivity) hα₂
    (fun μ y h3 h4 ↦ by
      have h5 := hA1 μ y h3.1 h4.1
      calc _ ≤ (c * (S.L * vectorBlockSpacing S y)) * ‖A' μ y‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hscale y h3) hc0.le) (norm_nonneg _)
        _ = c * S.L * (vectorBlockSpacing S y * ‖A' μ y‖) := by ring
        _ ≤ c * S.L * α := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = _ := mul_assoc _ _ _)
    (fun μ κ y h3 h4 h5 h6 ↦ by
      have h7 := hA2 μ κ y h3.1 h4.1 h5.1 h6.1
      calc _ ≤ (c * (S.L * vectorBlockSpacing S y)) ^ 2 *
              ‖Dfw (PairConcrete.aC S) U κ (A' μ) y‖ := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hscale y h3) hc0.le) 2)
            (norm_nonneg _)
        _ = c ^ 2 * S.L ^ 2 * (vectorBlockSpacing S y ^ 2 *
            ‖Dfw (PairConcrete.aC S) U κ (A' μ) y‖) := by ring
        _ ≤ c ^ 2 * S.L ^ 2 * α := mul_le_mul_of_nonneg_left h7 (by positivity)
        _ = _ := mul_assoc _ _ _)
    hγ.1 hγne (by
      rw [hd', hva]
      linarith only [mul_le_mul_of_nonneg_left hd hη.le])
    hxX' hxeX' hγX' (fun ν ↦ by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hH ν) hc0.le)
    (fun κ ν ↦ by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul hc2 (hf κ ν) (by positivity) hc0.le) (fun κ ν k hk ↦ by
      -- the quotient in the unit `a_j`, from the norm of the block
      suffices hs : vectorBlockSpacing S x ^ 2 * ‖Ad (V.hol (γ.take k))
          (Dfw (PairConcrete.aC S) V κ (H ν) (pend x (γ.take k))) -
            Dfw (PairConcrete.aC S) V κ (H ν) x‖ ≤ h * ((k : ℝ) / (S.L : ℝ) ^ j) ^ β by
        rw [mul_pow, mul_assoc]
        refine (mul_le_mul hc2 hs (by positivity) hc0.le).trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) ?_ hβ0) hh) hc0.le
        rw [← hratio]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_of_le_one_left hv.le hc1)
      have hs := (shortest_split hγ k).1
      have hlen : (γ.take k).length = k := by rw [List.length_take]; exact min_eq_left hk
      have hkd : k ≤ Blocks.half S.L j := by rw [hγ.2.2] at hk; omega
      by_cases hz : x = pend x (γ.take k)
      · have hk0 : k = 0 := by rw [← hlen, hs.2.2, ← hz, hd0]
        subst hk0
        simp only [List.take_zero, pend, Config.hol, List.map_nil, List.prod_nil, Ad_one, sub_self,
          norm_zero, mul_zero]
        exact mul_nonneg hh (Real.rpow_nonneg (by positivity) _)
      · have hsc : S.toDomSeq.sc (bc S.toDomSeq x) = j := sc_bc S.toDomSeq x
        have hdk : Blocks.d1 x (pend x (γ.take k)) = k := by rw [← hs.2.2, hlen]
        have hp := piece_le V (β := β) H (κ, ν) hs hz (by rw [hsc, hdk]; omega)
          (by rw [hsc, hdk]; omega)
        rw [hsc, hdk] at hp
        have h3 := (sq_mul_yMod_le_yNorm V β H x).trans hY
        have hr : 0 ≤ ((k : ℝ) / (S.L : ℝ) ^ j) ^ β := Real.rpow_nonneg (by positivity) _
        calc _ ≤ vectorBlockSpacing S x ^ 2 *
                (((k : ℝ) / (S.L : ℝ) ^ j) ^ β * yMod V β H (blkPt x)) :=
              mul_le_mul_of_nonneg_left hp (by positivity)
          _ = ((k : ℝ) / (S.L : ℝ) ^ j) ^ β *
                (vectorBlockSpacing S x ^ 2 * yMod V β H (blkPt x)) := by ring
          _ ≤ ((k : ℝ) / (S.L : ℝ) ^ j) ^ β * h := mul_le_mul_of_nonneg_left h3 hr
          _ = _ := mul_comm _ _)
  rw [hd', hγ.2.1] at key
  -- back to the unit `a_j`
  set q : ℝ := (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j with hq
  have hq0 : 0 ≤ q := by positivity
  have hr : (a0 S * Blocks.d1 x x' / (c * vectorBlockSpacing S x)) ^ β ≤ c⁻¹ * q ^ β := by
    rw [show a0 S * Blocks.d1 x x' / (c * vectorBlockSpacing S x) = c⁻¹ * q by
      rw [hq, ← hratio]; field_simp, Real.mul_rpow (by positivity) hq0]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le ((one_le_inv₀ hc0).2 hc1) hβ1)
      (Real.rpow_nonneg hq0 _)
  have h3 := key.trans (mul_le_mul_of_nonneg_left hr (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc _ = _ := by ring
    _ ≤ _ := h3
    _ = _ := by field_simp

/-- **The Hölder bound at the gauge field from the norms of the blocks** (Core, the proof of
`lem:boundary-field-first`, "The bound"): let `𝐔 = e^{ia₀A'}U` on `X`, with `a_i‖A'‖` and
`a_i²‖∇_U A'‖` at most one in the units of the sites, and let the norms of `H` on the blocks of `x`
and `x'`, formed with `𝐔`, be at most `h`.  For `|x - x'|₁ ≤ a_j`, `j` the scale of `x`,
`a_j² ‖Ad_{U(γ)}(∇_U H)(x') - (∇_U H)(x)‖ ≤ 25000 L⁴ h (|x - x'|₁/a_j)^β`. -/
theorem norm_gradU_sub_le_of_yNorm (hL : 2 ≤ S.L) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {U V : Config N (SequenceAverages.N0 S)} (hU : U.IsGaugeField) (A' H : Forms) {X : Set Fine}
    {β h : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hV : ∀ μ y, y ∈ X → y + unit _ μ ∈ X →
      V μ y = expU (Complex.I • (((a0 S : ℝ) : ℂ) • A' μ y)) * U μ y)
    (hA1 : ∀ μ y, y ∈ X → y + unit _ μ ∈ X → vectorBlockSpacing S y * ‖A' μ y‖ ≤ 1)
    (hA2 : ∀ μ κ y, y ∈ X → y + unit _ κ ∈ X → y + unit _ μ ∈ X → y + unit _ κ + unit _ μ ∈ X →
      vectorBlockSpacing S y ^ 2 * ‖Dfw (PairConcrete.aC S) U κ (A' μ) y‖ ≤ 1)
    {μ ν : Fin 4} {x x' : Fine} {γ : List (Bond (SequenceAverages.N0 S))}
    (hx : x ∈ X) (hxe : x + unit _ μ ∈ X) (hx' : x' ∈ X) (hxe' : x' + unit _ μ ∈ X) (hne : x ≠ x')
    (hγ : IsShortest x x' γ) (hd : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc x)
    (hγX : ∀ b ∈ γ, b.site ∈ X ∧ b.plus ∈ X ∧ b.site + unit _ μ ∈ X ∧ b.plus + unit _ μ ∈ X)
    (hY : yNorm V β H (blkPt x) ≤ h) (hY' : yNorm V β H (blkPt x') ≤ h) :
    vectorBlockSpacing S x ^ 2 * ‖Ad (U.hol γ) (Dfw (PairConcrete.aC S) U μ (H ν) x') -
      Dfw (PairConcrete.aC S) U μ (H ν) x‖ ≤
        25000 * S.L ^ 4 * h * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc x) ^ β := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) < S.L := zero_lt_one.trans_le hL1
  have hh : 0 ≤ h := (yNorm_nonneg V β H (blkPt x)).trans hY
  set c : ℝ := 1 / (50 * S.L ^ 2) with hc
  have hc0 : 0 < c := by positivity
  have hL2 : (1 : ℝ) ≤ S.L ^ 2 := one_le_pow₀ hL1
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]
    linarith only [hL2]
  by_cases hnear : 2 * (Blocks.d1 x x' : ℝ) ≤ c * (S.L : ℝ) ^ S.toDomSeq.sc x
  · -- near sites
    refine (norm_gradU_sub_le_of_two_mul_d1_le hL hRM hU A' H hβ0 hβ1 hc0 hc1
      (by rw [hc]; field_simp; exact le_rfl) hV hA1 hA2 hx hxe hne hγ hnear hγX hY).trans_eq ?_
    rw [hc]
    field_simp
    ring
  · -- distant sites
    set q : ℝ := (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc x with hq
    have hq0 : 0 ≤ q := by positivity
    have h1 : 1 ≤ 100 * S.L ^ 2 * q ^ β := by
      have h2 : 1 ≤ 100 * S.L ^ 2 * q := by
        have h3 := (not_le.1 hnear).le
        rw [hc, one_div, inv_mul_le_iff₀ (by positivity)] at h3
        rw [hq, mul_div_assoc', le_div_iff₀ (by positivity)]
        linarith only [h3]
      have h4 := Real.one_le_rpow h2 hβ0
      rw [Real.mul_rpow (by positivity) hq0] at h4
      exact h4.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by linarith only [hL2]) hβ1) (Real.rpow_nonneg hq0 _))
    have h2 : ‖Ad (U.hol γ) (Dfw (PairConcrete.aC S) U μ (H ν) x') -
        Dfw (PairConcrete.aC S) U μ (H ν) x‖ ≤ ‖Dfw (PairConcrete.aC S) U μ (H ν) x'‖ +
          ‖Dfw (PairConcrete.aC S) U μ (H ν) x‖ := by
      refine (norm_sub_le _ _).trans_eq ?_
      rw [SupportCont.opNorm_Ad_unitary (hol_isU hU γ)]
    have h3 := norm_gradU_le_one_add_mul_of_yNorm A' H (ν := ν) le_rfl (hV μ x hx hxe)
      (hA1 μ x hx hxe) hY
    have h4 := norm_gradU_le_one_add_mul_of_yNorm A' H (ν := ν) le_rfl (hV μ x' hx' hxe')
      (hA1 μ x' hx' hxe') hY'
    have h5 : vectorBlockSpacing S x ^ 2 * ‖Dfw (PairConcrete.aC S) U μ (H ν) x'‖ ≤
        S.L ^ 2 * (17 * h) := by
      calc _ ≤ (S.L * vectorBlockSpacing S x') ^ 2 * ‖Dfw (PairConcrete.aC S) U μ (H ν) x'‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (vectorBlockSpacing_pos S x).le
              (vectorBlockSpacing_le_mul hRM ((Blocks.dinf_le_d1 _ _).trans hd)) 2) (norm_nonneg _)
        _ = S.L ^ 2 * (vectorBlockSpacing S x' ^ 2 *
            ‖Dfw (PairConcrete.aC S) U μ (H ν) x'‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [h4]) (by positivity)
    have h6 : vectorBlockSpacing S x ^ 2 * ‖Ad (U.hol γ) (Dfw (PairConcrete.aC S) U μ (H ν) x') -
        Dfw (PairConcrete.aC S) U μ (H ν) x‖ ≤ 34 * S.L ^ 2 * h := by
      have h7 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (vectorBlockSpacing S x))
      have h8 := mul_le_mul_of_nonneg_right hL2 hh
      linarith only [h3, h5, h7, h8]
    calc _ ≤ 34 * S.L ^ 2 * h * 1 := by rwa [mul_one]
      _ ≤ 34 * S.L ^ 2 * h * (100 * S.L ^ 2 * q ^ β) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 3400 * (S.L ^ 4 * h * q ^ β) := by ring
      _ ≤ 25000 * (S.L ^ 4 * h * q ^ β) := by gcongr; norm_num
      _ = _ := by ring

end CoreLean.WilsonLoop

end
