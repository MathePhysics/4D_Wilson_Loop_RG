module

public import CoreLean.WilsonLoop.Core.BlockNormParts
public import CoreLean.WilsonLoop.Core.BlockPoint
public import CoreLean.WilsonLoop.Core.FullSeqLayers
import CoreLean.LAGridExtend
import CoreLean.LocalUnitsEnvelopes
import CoreLean.WilsonLoop.Core.BondDisplacement
import CoreLean.WilsonLoop.Core.TranslatedTransports
import CoreLean.WilsonLoop.ForMathlib.Analysis.HolderInterpolation

/-!
# The block norm of a field on blocks of one scale, and its interpolation

The block norm `N_y(u)` of a field (Core `def:block-bounds`(ii)) is the supremum over `Δ(y)` of
`a_y⁻¹‖u‖ + ‖∇u‖` plus the Hölder modulus of `∇u` on `Δ̃(y)`.  This file passes between `N_y` and
pointwise bounds.  When all blocks have one scale it proves the interpolation of
Supplement `lem:two-run-one-cube`(e): a field whose block norms with the exponent `β₀` are bounded,
and whose values are small, has a small block norm with each exponent `β < β₀`.

## Main statements

* `norm_Dfw_le_of_segment`: a covariant difference from the values at the ends of a segment.
* `WalkFamilies.norm_Dfw_le_retainedBlockNorm_field`,
  `WalkFamilies.norm_Ad_Dfw_sub_le_retainedBlockNorm_field`,
  `WalkFamilies.retainedBlockNorm_field_le`: the block norm of a field and pointwise bounds.
* `SeqDom.IsFull.exists_mem_blockTilde`: two sites nearer than `Lⁿ` lie in one enlarged block.
* `SeqDom.IsFull.retainedBlockNorm_field_sub_le_interp`: the interpolation.

## Implementation notes

* The fields have any number `k` of components, so `0`-forms (`fieldKind`) and `1`-forms
  (`fieldKind1`) are the cases `k = 1` and `k = 4`.
* The transports run along one straight segment, so the curvature does not enter.  The segment has
  the length `max(a₀, τ^{1/(1+β₀)} a_n)`.  With one bond the bound needs no Hölder quotient, and the
  cases `n = 0` and `τ = 0` are not special.

## References

* Supplement `lem:two-run-one-cube`(e).
* Core `def:block-bounds`, `eq:local-holder-norm`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages WalkLocal WalkFamilies Transports SmallFieldBlocks SFBounds
  Blocks LatticePaths WilsonLoop

variable {N : ℕ}

/-! ### Straight segments -/

/-- A straight segment shorter than half the period is a shortest path. -/
theorem Transports.isShortest_seg {n : ℕ} [NeZero n] (x : Site n) (μ : Fin 4) {i : ℕ}
    (hi : 2 * i < n) : IsShortest x (x + i • unit n μ) (seg μ true x i) := by
  refine ⟨MultiscaleAverages.isPath_of_chain _ _ (chain_seg μ true i x),
    (SFBounds.endpt_eq_pend _ _).symm.trans (endpt_seg μ true i x), ?_⟩
  have e : x + i • unit n μ = ofs x (Pi.single μ (i : ℤ)) := by
    have := ofs_add_single x 0 μ (i : ℤ)
    rw [zero_add, ofs_zero, natCast_zsmul] at this
    exact this.symm
  rw [length_seg, e, d1]
  simp only [← natAbs_displacement]
  rw [displacement_ofs x fun κ ↦ ?_]
  · rw [Finset.sum_eq_single μ (fun ν _ hν ↦ by simp [hν]) (by simp)]
    simp
  · rcases eq_or_ne κ μ with rfl | hκ
    · simp only [Pi.single_eq_same, Nat.abs_cast]
      exact_mod_cast hi
    · simpa [hκ] using NeZero.pos n

/-- The transport along a straight segment of `i + 1` bonds. -/
theorem LatticePaths.hol_seg_succ_right {n : ℕ} [NeZero n] (U : Config N n) (μ : Fin 4) :
    ∀ (i : ℕ) (x : Site n),
      U.hol (seg μ true x (i + 1)) = U.hol (seg μ true x i) * U μ (x + i • unit n μ)
  | 0, x => by simp [seg, Config.hol, Config.val]
  | i + 1, x => by
    rw [seg, hol_cons, hol_seg_succ_right U μ i, ← mul_assoc, ← hol_cons]
    congr 2
    rw [show dvec μ true = unit n μ from rfl, succ_nsmul]
    abel

/-- **The first difference from the values at the two ends of a segment** (Supplement
`lem:two-run-one-cube`(e)): the covariant difference of `f` at `x` is at most `2S/t + R`, if `f` is
at most `S` at `x` and at the end of the segment of `⌈t/a⌉` bonds, and the differences along the
segment, transported to `x`, vary by at most `R`. -/
theorem norm_Dfw_le_of_segment {n : ℕ} [NeZero n] {U : Config N n} (hU : U.IsGaugeField)
    {f : Form0 N n} {a t S R : ℝ} (ha : 0 < a) (ht : 0 < t) {μ : Fin 4} {x : Site n}
    (hx : ‖f x‖ ≤ S) (hend : ‖f (x + ⌈t / a⌉₊ • unit n μ)‖ ≤ S)
    (h : ∀ i : ℕ, i * a < t → ‖Ad (U.hol (seg μ true x i)) (Dfw (a : ℂ) U μ f (x + i • unit n μ)) -
      Dfw (a : ℂ) U μ f x‖ ≤ R) :
    ‖Dfw (a : ℂ) U μ f x‖ ≤ 2 * S / t + R := by
  set g : ℤ → Matrix (Fin N) (Fin N) ℂ := fun i ↦
    Ad (U.hol (seg μ true x i.toNat)) (f (x + i.toNat • unit n μ)) with hg
  have hgn (i : ℕ) : g i = Ad (U.hol (seg μ true x i)) (f (x + i • unit n μ)) := rfl
  have key (i : ℕ) : a⁻¹ • fwdDiff 1 g (i : ℤ) =
      Ad (U.hol (seg μ true x i)) (Dfw (a : ℂ) U μ f (x + i • unit n μ)) := by
    have e : ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [fwdDiff, e, hgn, hgn, hol_seg_succ_right, Ad_mul, Dfw, Ad_smul, Ad_sub, succ_nsmul,
      ← add_assoc, ← Complex.ofReal_inv, Complex.coe_smul]
  have key₀ : a⁻¹ • fwdDiff 1 g 0 = Dfw (a : ℂ) U μ f x := by
    simpa [seg, Config.hol, Ad_one] using key 0
  have hnorm (i : ℕ) : ‖g i‖ = ‖f (x + i • unit n μ)‖ :=
    SupportCont.opNorm_Ad_unitary (hol_isU hU _) _
  rw [← key₀]
  refine norm_discreteDeriv_le_of_segment ha ht ?_ ?_ fun i hi ↦ ?_
  · simpa [seg, Config.hol, Ad_one] using (hnorm 0).trans_le (by simpa using hx)
  · rw [zero_add, hnorm]
    exact hend
  · rw [zero_add, key, key₀]
    exact h i hi

/-! ### The block norm of a field and pointwise bounds -/

namespace WalkFamilies

variable {S : SeqDom} {k : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

section Bounds

variable {U : Config N (SequenceAverages.N0 S)} {β : ℝ} {y : Bp S}

/-- **The block norm `N_y(u)` bounds the covariant differences on `Δ(y)`** (Core
`def:block-bounds`(ii)). -/
theorem norm_Dfw_le_retainedBlockNorm_field [NeZero N] {u : Fin k → Fine → Mat} {x : Fine}
    (hx : x ∈ blockOf y) (i : Fin k) (μ : Fin 4) :
    ‖Dfw (a0 S : ℂ) U μ (u i) x‖ ≤ retainedBlockNorm U β (.field k) u y := by
  have hsp : 0 ≤ (a0 S * aB S y)⁻¹ := inv_nonneg.2 (mul_pos (a0_pos S) (aB_pos S y)).le
  rw [retainedBlockNorm_field_eq]
  calc _ ≤ ‖fun j : Fin k × Fin 4 ↦ Dfw (a0 S : ℂ) U j.2 (u j.1) x‖ :=
        norm_le_pi_norm (fun j : Fin k × Fin 4 ↦ Dfw (a0 S : ℂ) U j.2 (u j.1) x) (i, μ)
    _ ≤ (a0 S * aB S y)⁻¹ * ‖fun i ↦ u i x‖ +
          ‖fun j : Fin k × Fin 4 ↦ Dfw (a0 S : ℂ) U j.2 (u j.1) x‖ :=
        le_add_of_nonneg_left (mul_nonneg hsp (norm_nonneg _))
    _ ≤ _ := le_csSup ((Finset.finite_toSet _).image _).bddAbove ⟨x, hx, rfl⟩
    _ ≤ _ := le_add_of_nonneg_right (localHolder_nonneg U β _ y)

/-- **The block norm `N_y(u)` bounds the Hölder quotient of the covariant differences on `Δ̃(y)`**
(Core `def:block-bounds`(ii), `eq:local-holder-norm`). -/
theorem norm_Ad_Dfw_sub_le_retainedBlockNorm_field [NeZero N] {u : Fin k → Fine → Mat}
    {x x' : Fine} (hx : x ∈ blockTilde y) (hx' : x' ∈ blockTilde y) (hne : x ≠ x')
    {γ : List (Bond (SequenceAverages.N0 S))} (hγ : IsShortest x x' γ) (i : Fin k) (μ : Fin 4) :
    ‖Ad (U.hol γ) (Dfw (a0 S : ℂ) U μ (u i) x') - Dfw (a0 S : ℂ) U μ (u i) x‖ ≤
      retainedBlockNorm U β (.field k) u y * ((d1 x x' : ℝ) / aB S y) ^ β := by
  refine (le_localHolder U β (fun j : Fin k × Fin 4 ↦ Dfw (a0 S : ℂ) U j.2 (u j.1)) y (i, μ)
    hx hx' hne hγ).trans ?_
  rw [mul_comm]
  have := aB_pos S y
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [retainedBlockNorm_field_eq]
  refine le_add_of_nonneg_left (Real.sSup_nonneg (Set.forall_mem_image.2 fun x _ ↦ ?_))
  exact add_nonneg (mul_nonneg (inv_nonneg.2 (mul_pos (a0_pos S) (aB_pos S y)).le)
    (norm_nonneg _)) (norm_nonneg _)

/-- **A bound of the block norm `N_y(u)` from pointwise bounds** (Core `def:block-bounds`(ii)): of
the values and of the covariant differences on `Δ(y)`, and of the Hölder quotients of the
differences on `Δ̃(y)`. -/
theorem retainedBlockNorm_field_le {u : Fin k → Fine → Mat} {M₀ M₁ M₂ : ℝ} (h₀ : 0 ≤ M₀)
    (h₁ : 0 ≤ M₁) (h₂ : 0 ≤ M₂)
    (hu : ∀ i, ∀ x ∈ blockOf y, ‖u i x‖ ≤ a0 S * aB S y * M₀)
    (hD : ∀ i μ, ∀ x ∈ blockOf y, ‖Dfw (a0 S : ℂ) U μ (u i) x‖ ≤ M₁)
    (hH : ∀ i μ, ∀ x ∈ blockTilde y, ∀ x' ∈ blockTilde y, x ≠ x' → ∀ γ, IsShortest x x' γ →
      ‖Ad (U.hol γ) (Dfw (a0 S : ℂ) U μ (u i) x') - Dfw (a0 S : ℂ) U μ (u i) x‖ ≤
        M₂ * ((d1 x x' : ℝ) / aB S y) ^ β) :
    retainedBlockNorm U β (.field k) u y ≤ M₀ + M₁ + M₂ := by
  have hsp := mul_pos (a0_pos S) (aB_pos S y)
  rw [retainedBlockNorm_field_eq]
  refine add_le_add (Real.sSup_le (Set.forall_mem_image.2 fun x hx ↦ add_le_add ?_ ?_)
    (add_nonneg h₀ h₁)) (Real.sSup_le ?_ h₂)
  · rw [inv_mul_le_iff₀ hsp]
    exact (pi_norm_le_iff_of_nonneg (mul_nonneg hsp.le h₀)).2 fun i ↦ hu i x hx
  · exact (pi_norm_le_iff_of_nonneg h₁).2 fun j ↦ hD j.1 j.2 x hx
  · rintro _ ⟨j, x, x', γ, hx, hx', hne, hγ, rfl⟩
    have hpos : 0 < (d1 x x' : ℝ) / aB S y :=
      div_pos (by exact_mod_cast d1_pos hne) (aB_pos S y)
    rw [Real.rpow_neg hpos.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hpos _), mul_comm]
    exact hH j.1 j.2 x hx x' hx' hne γ hγ

end Bounds

end WalkFamilies

/-! ### Blocks of one scale -/

namespace Lattices.SeqDom.IsFull

variable {S : SeqDom} {n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

theorem mem_blockTilde_iff (h : S.IsFull n) {y : Bp S} {x : Fine} :
    x ∈ blockTilde y ↔ dinf x y.1 < S.L ^ n := by
  rw [blockTilde, Set.mem_ofPred_eq, h.sc_eq]

theorem aB_eq (h : S.IsFull n) (y : Bp S) : aB S y = (S.L : ℝ) ^ n := by
  rw [aB, h.sc_eq]

/-- A site is within `½(Lⁿ - 1)` of the centre of its block. -/
theorem two_mul_dinf_blockPoint_lt (h : S.IsFull n) (x : Fine) :
    2 * dinf x (blockPoint x).1 < S.L ^ n := by
  have hz : dinf x (bc S.toDomSeq x) ≤ half S.L (S.toDomSeq.sc x) :=
    SmallFieldBlocks.dinf_bc_le S.toDomSeq x
  rw [h.sc_eq] at hz
  have hK := two_half_add_one S.L_odd n
  rw [blockPoint_coe]
  omega

/-- The block `Δ(y)` lies in the enlarged block `Δ̃(y)`. -/
theorem mem_blockTilde_of_mem_blockOf (h : S.IsFull n) {y : Bp S} {x : Fine} (hx : x ∈ blockOf y) :
    x ∈ blockTilde y := by
  have hx' : dinf x y.1 ≤ half S.L (S.toDomSeq.sc y.1) :=
    Finset.sup_le fun ν _ ↦ cd_le_of_mem hx ν
  have := two_half_add_one S.L_odd n
  rw [h.sc_eq] at hx'
  exact h.mem_blockTilde_iff.2 (by omega)

/-- **Two sites at a distance below `Lⁿ` lie in the same enlarged block `Δ̃(z)`** (Core
`eq:local-holder-norm`), when all blocks have the scale `n`. -/
theorem exists_mem_blockTilde (h : S.IsFull n) {x x' : Fine} (hx : dinf x x' < S.L ^ n) :
    ∃ z : Bp S, x ∈ blockTilde z ∧ x' ∈ blockTilde z := by
  have hK := two_half_add_one S.L_odd n
  set d := displacement x x' with hd
  have hdν (ν : Fin 4) : (d ν).natAbs ≤ 2 * half S.L n := by
    have h₁ : (d ν).natAbs = cd (x' ν - x ν) := rfl
    have h₂ := cd_le_dinf x' x ν
    rw [dinf_comm] at h₂
    omega
  -- the block of the midpoint
  have hz := h.two_mul_dinf_blockPoint_lt (ofs x fun ν ↦ d ν / 2)
  set z := blockPoint (ofs x fun ν ↦ d ν / 2)
  have h₁ : dinf x (ofs x fun ν ↦ d ν / 2) ≤ half S.L n := by
    rw [dinf_comm]
    refine GridMaps.dinf_ofs_self_le x fun ν ↦ ?_
    have := hdν ν
    rw [abs_le]
    omega
  have h₂ : dinf x' (ofs x fun ν ↦ d ν / 2) ≤ half S.L n := by
    rw [← ofs_displacement x x']
    refine GridMaps.dinf_ofs_le' x fun ν ↦ ?_
    have := hdν ν
    change |d ν - d ν / 2| ≤ _
    rw [abs_le]
    omega
  refine ⟨z, h.mem_blockTilde_iff.2 ?_, h.mem_blockTilde_iff.2 ?_⟩
  · have := dinf_triangle x (ofs x fun ν ↦ d ν / 2) z.1
    omega
  · have := dinf_triangle x' (ofs x fun ν ↦ d ν / 2) z.1
    omega

/-! ### The interpolation -/

/-- `2Lⁿ` is less than the number of sites per side. -/
theorem two_mul_pow_lt_N0 (h : S.IsFull n) : 2 * S.L ^ n < SequenceAverages.N0 S := by
  have hL : 1 < S.L := by have := S.three_le_L; omega
  have := S.one_le_mT
  have := h.le_k
  rw [SequenceAverages.N0_eq]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hL (by omega)) two_pos

variable [NeZero N] {k : ℕ} {U : Config N (SequenceAverages.N0 S)} {y : Bp S} {β₀ τ b : ℝ}

/-- **The first differences of a small field** (Supplement `lem:two-run-one-cube`(e)), when all
blocks have the scale `n`: if the block norms of `w` with the exponent `β₀` are at most `b` near
`y`, and `‖w‖ ≤ τ a_n b` there, then the covariant differences on `Δ̃(y)` are at most
`3 b τ^{β₀/(1+β₀)}`.  The segment along which the differences are compared has the length
`τ^{1/(1+β₀)} a_n`, and at least one bond. -/
theorem norm_Dfw_le_interp (h : S.IsFull n) (hU : U.IsGaugeField) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ)
    (hτ₁ : τ ≤ 1) (hb : 0 ≤ b) {w : Fin k → Fine → Mat}
    (hw : ∀ z : Bp S, dinf z.1 y.1 ≤ 2 * S.L ^ n → retainedBlockNorm U β₀ (.field k) w z ≤ b)
    (hv : ∀ i x, dinf x y.1 ≤ 3 * S.L ^ n → ‖w i x‖ ≤ τ * (S.L ^ n * a0 S) * b)
    {x : Fine} (hx : x ∈ blockTilde y) (i : Fin k) (μ : Fin 4) :
    ‖Dfw (a0 S : ℂ) U μ (w i) x‖ ≤ 3 * b * τ ^ (β₀ / (1 + β₀)) := by
  have ha := a0_pos S
  have hK : (1 : ℝ) ≤ (S.L : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hKN : 1 ≤ S.L ^ n := Nat.one_le_pow _ _ S.Lpos
  have hxy := h.mem_blockTilde_iff.1 hx
  -- the length `σ = τ^{1/(1+β₀)}` of the segment in units of `a_n`, with `τ = σ σ^{β₀}`
  set σ := τ ^ (1 / (1 + β₀)) with hσ
  have hσ₀ : 0 ≤ σ := by positivity
  have hσ₁ : σ ≤ 1 := Real.rpow_le_one hτ hτ₁ (by positivity)
  have hσβ : σ ^ β₀ = τ ^ (β₀ / (1 + β₀)) := by
    rw [hσ, ← Real.rpow_mul hτ]
    congr 1
    ring
  have hτσ : τ = σ * σ ^ β₀ := by
    rw [hσ, ← Real.rpow_mul hτ, ← Real.rpow_add_of_nonneg hτ (by positivity) (by positivity)]
    rw [show 1 / (1 + β₀) + 1 / (1 + β₀) * β₀ = 1 by field_simp, Real.rpow_one]
  set t := max 1 ((S.L : ℝ) ^ n * σ) with ht
  have ht₀ : 0 < t := lt_max_of_lt_left one_pos
  have htK : t ≤ (S.L : ℝ) ^ n := max_le hK (mul_le_of_le_one_right (by positivity) hσ₁)
  have hend : ⌈t * a0 S / a0 S⌉₊ ≤ S.L ^ n := by
    rw [mul_div_cancel_right₀ _ ha.ne', Nat.ceil_le]
    exact_mod_cast htK
  have hseg (j : ℕ) : dinf (x + j • unit _ μ) x ≤ j :=
    MultiscaleAverages.dinf_add_nsmul_dvec_le x μ true j
  rw [← hσβ]
  refine (norm_Dfw_le_of_segment hU (t := t * a0 S) (S := τ * (S.L ^ n * a0 S) * b)
    (R := b * σ ^ β₀) ha (by positivity) (hv i x (by omega)) (hv i _ ?_) fun j hj ↦ ?_).trans ?_
  · have := dinf_triangle (x + ⌈t * a0 S / a0 S⌉₊ • unit _ μ) x y.1
    have := hseg ⌈t * a0 S / a0 S⌉₊
    omega
  · -- the Hölder quotient on a block `Δ̃(z)` which contains both sites
    have hj' : (j : ℝ) < t := lt_of_mul_lt_mul_right hj ha.le
    rcases j.eq_zero_or_pos with rfl | hj₀
    · simp only [seg, Config.hol, List.map_nil, List.prod_nil, zero_smul, add_zero, Ad_one,
        sub_self, norm_zero]
      positivity
    have hjσ : (j : ℝ) < S.L ^ n * σ := (lt_max_iff.1 hj').resolve_left
      (not_lt.2 (by exact_mod_cast hj₀))
    have hjK : j < S.L ^ n := by exact_mod_cast hj'.trans_le htK
    have hγ := isShortest_seg x μ (i := j) (by have := h.two_mul_pow_lt_N0; omega)
    have hd : d1 x (x + j • unit _ μ) = j := hγ.2.2.symm.trans (length_seg μ true j x)
    have hne : x ≠ x + j • unit _ μ := fun e ↦ by
      rw [← e, d1_self] at hd
      omega
    obtain ⟨z, hz, hz'⟩ := h.exists_mem_blockTilde (x := x) (x' := x + j • unit _ μ)
      ((dinf_comm _ _).trans_lt ((hseg j).trans_lt hjK))
    have hzy : dinf z.1 y.1 ≤ 2 * S.L ^ n := by
      have := dinf_triangle z.1 x y.1
      have := h.mem_blockTilde_iff.1 hz
      rw [dinf_comm] at this
      omega
    refine (norm_Ad_Dfw_sub_le_retainedBlockNorm_field (β := β₀) (u := w) hz hz' hne hγ i μ).trans
      (mul_le_mul (hw z hzy) ?_ (by have := aB_pos S z; positivity) hb)
    rw [hd, h.aB_eq]
    refine Real.rpow_le_rpow (by positivity) ?_ hβ₀.le
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact hjσ.le
  · have hle : 2 * (τ * (S.L ^ n * a0 S) * b) / (t * a0 S) ≤ 2 * b * σ ^ β₀ := by
      rw [div_le_iff₀ (by positivity)]
      calc 2 * (τ * (S.L ^ n * a0 S) * b) = 2 * b * σ ^ β₀ * (S.L ^ n * σ * a0 S) := by
            conv_lhs => rw [hτσ]
            ring
        _ ≤ _ := by gcongr; exact le_max_right _ _
    linarith

/-- **The interpolation in the block norm of a field** (Supplement `lem:two-run-one-cube`(e)), when
all blocks have the scale `n`: if the block norms of `u` and `v` with the exponent `β₀` are at most
`b` near `y`, and `‖u - v‖ ≤ τ a_n b` there with `τ ≤ 1`, then the block norm of `u - v` at `y`
with an exponent `β ≤ β₀` is at most `19 τ^{(β₀-β)/(1+β₀)} b`. -/
theorem retainedBlockNorm_field_sub_le_interp (h : S.IsFull n) (hU : U.IsGaugeField) {β : ℝ}
    (hβ : 0 < β) (hββ₀ : β ≤ β₀) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hb : 0 ≤ b)
    {u v : Fin k → Fine → Mat}
    (hu : ∀ z : Bp S, dinf z.1 y.1 ≤ 2 * S.L ^ n → retainedBlockNorm U β₀ (.field k) u z ≤ b)
    (hv : ∀ z : Bp S, dinf z.1 y.1 ≤ 2 * S.L ^ n → retainedBlockNorm U β₀ (.field k) v z ≤ b)
    (huv : ∀ i x, dinf x y.1 ≤ 3 * S.L ^ n → ‖u i x - v i x‖ ≤ τ * sp S.L S.k n * b) :
    retainedBlockNorm U β (.field k) (u - v) y ≤ 19 * τ ^ ((β₀ - β) / (1 + β₀)) * b := by
  have hβ₀ := hβ.trans_le hββ₀
  have ha := a0_pos S
  have hw (z : Bp S) (hz : dinf z.1 y.1 ≤ 2 * S.L ^ n) :
      retainedBlockNorm U β₀ (.field k) (u - v) z ≤ 2 * b := by
    have e := retainedBlockNorm_field_smul U β₀ (-1) v z
    rw [norm_neg, norm_one, one_mul, neg_one_smul] at e
    rw [sub_eq_add_neg, two_mul]
    exact (retainedBlockNorm_field_add_le U β₀ u (-v) z).trans (add_le_add (hu z hz)
      (e.trans_le (hv z hz)))
  have hD {x : Fine} (hx : x ∈ blockTilde y) (i : Fin k) (μ : Fin 4) :=
    h.norm_Dfw_le_interp hU hβ₀ hτ hτ₁ (b := 2 * b) (by positivity) hw (fun i x hx ↦
      (huv i x hx).trans (by
        rw [show sp S.L S.k n = S.L ^ n * a0 S from rfl]
        have : 0 ≤ τ * (S.L ^ n * a0 S) * b := by positivity
        linarith)) hx i μ
  -- the powers of `τ`
  set ρ := τ ^ ((β₀ - β) / (1 + β₀)) with hρ
  have hρ₀ : 0 ≤ ρ := by positivity
  have hτρ : τ ≤ ρ := by
    refine (Real.rpow_one τ).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge' hτ hτ₁
      (div_nonneg (by linarith) (by linarith)) ?_)
    rw [div_le_one (by linarith)]
    linarith
  have hσρ : τ ^ (β₀ / (1 + β₀)) ≤ ρ :=
    Real.rpow_le_rpow_of_exponent_ge' hτ hτ₁ (div_nonneg (by linarith) (by linarith))
      (by gcongr; linarith)
  have hσθ : (τ ^ (β₀ / (1 + β₀))) ^ (1 - β / β₀) = ρ := by
    rw [hρ, ← Real.rpow_mul hτ]
    congr 1
    have : 1 + β₀ ≠ 0 := by positivity
    field_simp
  refine (retainedBlockNorm_field_le (M₀ := ρ * b) (M₁ := 6 * ρ * b) (M₂ := 12 * ρ * b)
    (by positivity) (by positivity) (by positivity) (fun i x hx ↦ ?_) (fun i μ x hx ↦ ?_)
    fun i μ x hx x' hx' hne γ hγ ↦ ?_).trans_eq (by ring)
  · have hx' := h.mem_blockTilde_iff.1 (h.mem_blockTilde_of_mem_blockOf hx)
    refine (huv i x (by omega)).trans ?_
    rw [h.aB_eq, show sp S.L S.k n = S.L ^ n * a0 S from rfl]
    calc τ * (S.L ^ n * a0 S) * b ≤ ρ * (S.L ^ n * a0 S) * b := by gcongr
      _ = _ := by ring
  · refine (hD (h.mem_blockTilde_of_mem_blockOf hx) i μ).trans ?_
    calc 3 * (2 * b) * τ ^ (β₀ / (1 + β₀)) ≤ 3 * (2 * b) * ρ := by gcongr
      _ = _ := by ring
  · have hr : 0 < (d1 x x' : ℝ) / aB S y :=
      div_pos (by exact_mod_cast d1_pos hne) (aB_pos S y)
    set r := (d1 x x' : ℝ) / aB S y
    set σ := τ ^ (β₀ / (1 + β₀))
    have hσ₀ : 0 ≤ σ := by positivity
    have hθ : β / β₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hβ₀).2 hββ₀⟩
    have h₁ : ‖Ad (U.hol γ) (Dfw (a0 S : ℂ) U μ ((u - v) i) x') -
        Dfw (a0 S : ℂ) U μ ((u - v) i) x‖ ≤ 12 * b * σ := by
      refine (norm_sub_le _ _).trans ?_
      rw [SupportCont.opNorm_Ad_unitary (hol_isU hU γ)]
      linarith [hD hx i μ, hD hx' i μ]
    have h₂ := (norm_Ad_Dfw_sub_le_retainedBlockNorm_field (U := U) (β := β₀) (u := u - v)
      hx hx' hne hγ i μ).trans (mul_le_mul_of_nonneg_right (hw y (by rw [dinf_self]; omega))
        (by positivity))
    refine (Real.le_rpow_mul_rpow_of_le hθ (norm_nonneg _) h₁ h₂).trans ?_
    have hbθ : (12 * b) ^ (1 - β / β₀) * (12 * b) ^ (β / β₀) = 12 * b := by
      rw [← Real.rpow_add_of_nonneg (by positivity) (sub_nonneg.2 hθ.2) hθ.1, sub_add_cancel,
        Real.rpow_one]
    calc (12 * b * σ) ^ (1 - β / β₀) * (2 * b * r ^ β₀) ^ (β / β₀)
        ≤ (12 * b * σ) ^ (1 - β / β₀) * (12 * b * r ^ β₀) ^ (β / β₀) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hθ.1)
            (by positivity)
          gcongr
          norm_num
      _ = (12 * b) ^ (1 - β / β₀) * (12 * b) ^ (β / β₀) *
            (σ ^ (1 - β / β₀) * (r ^ β₀) ^ (β / β₀)) := by
          rw [Real.mul_rpow (x := 12 * b) (by positivity) hσ₀,
            Real.mul_rpow (x := 12 * b) (by positivity) (by positivity), mul_mul_mul_comm]
      _ = 12 * ρ * b * r ^ β := by
          rw [hbθ, hσθ, ← Real.rpow_mul hr.le, mul_div_cancel₀ _ hβ₀.ne']
          ring

end Lattices.SeqDom.IsFull
end CoreLean
