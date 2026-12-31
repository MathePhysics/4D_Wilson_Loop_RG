module

public import CoreLean.KindsTriple
public import CoreLean.LocalUnitsSource
public import CoreLean.MW2e3
public import CoreLean.ParamFinalA
public import CoreLean.RetainedDivergenceOperators
public import CoreLean.RetainedGlobalHolder
public import CoreLean.RetainedPairOperatorsStatement
public import CoreLean.WilsonLoop.Core.BackgroundFieldNorm

/-!
# The bounds of the operators as weighted sums

The bounds of the operators at a pair hold in weighted maximum norms, for every weight on the
determining set which varies slowly. With the weight `e^{-r d(·, y)}` a maximum over the determining
set is at most the sum `∑_z e^{-r d(z, y)} s(z)`, which is the form in which Core, `lem:collar-kernels`,
states them (`eq:weighted-sum`).

## Main definitions

* `CoreLean.WilsonLoop.determiningSum`: the sum `∑_z e^{-r d(z, y)} s(z)` over the determining set.
* `CoreLean.WilsonLoop.IsHolderSeen`: local Hölder bounds which are seen from a site.

## Main statements

* `CoreLean.WilsonLoop.minimiser_le_determiningSum`: the minimisers (`eq:base-minimiser`).
* `CoreLean.WilsonLoop.green_le_determiningSum`: the propagators (`eq:base-remainder`, the first bound).
* `CoreLean.WilsonLoop.increment_le_landauLocalHolderNorm`: the increments along short paths.
* `CoreLean.WilsonLoop.landauValueNorm_pfWeight_le`: the norm of a source which is seen from a site.

## References

* Core, `lem:collar-kernels`(iii), (iv), `eq:weighted-sum`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex WalkLocal SFBounds BlockFormDirichlet SequenceOperators

variable {N : ℕ} [NeZero N] {S : SeqDom}

/-- **The weighted sum** `∑_z e^{-r d(z, y)} s(z)` over the determining set of a sequence of domains
(Core, `eq:weighted-sum`). -/
def determiningSum (S : SeqDom) (r : ℝ) (s : Bp S → ℝ) (y : Bp S) : ℝ :=
  ∑ z, WalkFamilies.pfWeight S r y z * s z

/-- One term of the weighted sum of a nonnegative function is at most the sum. -/
theorem pfWeight_mul_le_determiningSum {r : ℝ} {s : Bp S → ℝ} (hs : ∀ z, 0 ≤ s z)
    (y z : Bp S) : WalkFamilies.pfWeight S r y z * s z ≤ determiningSum S r s y :=
  Finset.single_le_sum (f := fun z ↦ WalkFamilies.pfWeight S r y z * s z)
    (fun z _ ↦ mul_nonneg (Real.exp_pos _).le (hs z)) (Finset.mem_univ z)

theorem determiningSum_nonneg {r : ℝ} {s : Bp S → ℝ} (hs : ∀ z, 0 ≤ s z) (y : Bp S) :
    0 ≤ determiningSum S r s y :=
  Finset.sum_nonneg fun z _ ↦ mul_nonneg (Real.exp_pos _).le (hs z)

/-- The weight `e^{-r d(·, y)}` is `1` at the sites of the block of `y`. -/
theorem landauSiteWeight_pfWeight_self (r : ℝ) (x : Site (SequenceAverages.N0 S)) :
    landauSiteWeight (WalkFamilies.pfWeight S r
      ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩) x = 1 := by
  unfold landauSiteWeight WalkFamilies.pfWeight dB
  rw [SeqDom.dF_self, mul_zero, neg_zero, Real.exp_zero]

/-- **The bound of a minimiser as a weighted sum** (Core, `lem:collar-kernels`(iii), the first bound of
`eq:base-minimiser`): a bound in the weighted maximum norms for the rates up to `θ/2` gives, for data
`ν` with `a_c‖ν(c)‖ ≤ s(z)` at the bonds of the layers at `z`, the bound of the values and of the first
differences at `x` by the sum of `s` with the rate `r ≤ θ/2` about the block of `x`. -/
theorem minimiser_le_determiningSum {ΩD : Set (Tor (ellT S.L S.mT))}
    {V : Config N (SequenceAverages.N0 S)}
    {H : (LBond S → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Form1 N (SequenceAverages.N0 S)} {θ B r : ℝ}
    (h : RetainedPairMinimiserBound ΩD V H θ B) (hr₀ : 0 ≤ r) (hr : r ≤ θ / 2) {s : Bp S → ℝ}
    (hs : ∀ z, 0 ≤ s z) {ν : retainedLayerBonds S ΩD → Matrix (Fin N) (Fin N) ℂ}
    (hν : ∀ c : retainedLayerBonds S ΩD, c.val.ac * ‖ν c‖ ≤ s (layerInitialCenter c.val))
    (x : Site (SequenceAverages.N0 S)) :
    (∀ μ, vectorBlockSpacing S x * ‖H (extendLayerData S ν) μ x‖ ≤
      B * determiningSum S r s ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩) ∧
    ∀ κ μ, vectorBlockSpacing S x ^ 2 *
        ‖Dfw (PairConcrete.aC S) V κ (H (extendLayerData S ν) μ) x‖ ≤
      B * determiningSum S r s ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩ := by
  obtain ⟨y, hy⟩ : ∃ y : Bp S, y = ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩ :=
    ⟨_, rfl⟩
  have hw : landauSiteWeight (WalkFamilies.pfWeight S r y) x = 1 := hy ▸ landauSiteWeight_pfWeight_self r x
  rw [← hy]
  have hN : landauFieldNorm V (WalkFamilies.pfWeight S r y) (H (extendLayerData S ν)) ≤
      B * determiningSum S r s y := by
    refine h (WalkFamilies.pfWeight S r y) r hr₀ hr (WalkFamilies.pfWeight_rate hr₀ y) ν
      (determiningSum S r s y) (determiningSum_nonneg hs y) fun c ↦ ?_
    unfold retainedAverageLayerWeight
    rw [neg_neg, Real.rpow_one, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hν c) (Real.exp_pos _).le).trans
      (pfWeight_mul_le_determiningSum hs y (layerInitialCenter c.val))
  refine ⟨fun μ ↦ ?_, fun κ μ ↦ ?_⟩
  · have h₁ := landauSiteWeight_mul_vectorBlockSpacing_mul_norm_le_landauFieldNorm V
      (WalkFamilies.pfWeight S r y) (H (extendLayerData S ν)) μ x
    rw [hw, one_mul] at h₁
    exact h₁.trans hN
  · have h₁ := landauSiteWeight_mul_vectorBlockSpacing_sq_mul_norm_Dfw_le_landauFieldNorm V
      (WalkFamilies.pfWeight S r y) (H (extendLayerData S ν)) κ μ x
    rw [hw, one_mul] at h₁
    exact h₁.trans hN

/-- **The bound of a propagator as a weighted sum** (Core, `lem:collar-kernels`(iv), the first bound of
`eq:base-remainder`): for a source `f` with `a(x)³‖f(x)‖ ≤ s(z)` at the sites of the block of `z`, the
values and the first differences of `Hf` at `x` are bounded by the sum of `s` with the rate `r ≤ δ₀/8`
about the block of `x`. -/
theorem green_le_determiningSum {V : Config N (SequenceAverages.N0 S)}
    {F H : Module.End ℂ (Form1 N (SequenceAverages.N0 S))} {δ₀ Bg Bb γ r : ℝ} (hBg : 0 ≤ Bg)
    (h : RetainedPairGreenBound V F H δ₀ Bg Bb γ) (hr₀ : 0 ≤ r) (hr : r ≤ δ₀ / 8) {s : Bp S → ℝ}
    (hs : ∀ z, 0 ≤ s z) {f : Form1 N (SequenceAverages.N0 S)}
    (hf : ∀ μ x, vectorBlockSpacing S x ^ 3 * ‖f μ x‖ ≤
      s ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩)
    (x : Site (SequenceAverages.N0 S)) :
    (∀ μ, vectorBlockSpacing S x * ‖H f μ x‖ ≤
      2 * Bg * determiningSum S r s ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩) ∧
    ∀ κ μ, vectorBlockSpacing S x ^ 2 * ‖Dfw (PairConcrete.aC S) V κ (H f μ) x‖ ≤
      2 * Bg * determiningSum S r s
        ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩ := by
  obtain ⟨y, hy⟩ : ∃ y : Bp S, y = ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩ :=
    ⟨_, rfl⟩
  have hw : landauSiteWeight (WalkFamilies.pfWeight S r y) x = 1 := hy ▸ landauSiteWeight_pfWeight_self r x
  rw [← hy]
  have hN : landauFieldNorm V (WalkFamilies.pfWeight S r y) (H f) ≤
      2 * Bg * determiningSum S r s y := by
    refine (h (WalkFamilies.pfWeight S r y)
      (WalkFamilies.weight_rate_mono hr (WalkFamilies.pfWeight_rate hr₀ y)) f).1.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine landauValueNorm_le (WalkFamilies.pfWeight S r y) (-3) f fun μ z ↦ ?_
    have h₃ : vectorBlockSpacing S z ^ (-(-3) : ℝ) = vectorBlockSpacing S z ^ (3 : ℕ) := by
      rw [neg_neg, ← Real.rpow_natCast]
      norm_num
    rw [h₃, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hf μ z) (Real.exp_pos _).le).trans
      (pfWeight_mul_le_determiningSum hs y
        ⟨SmallFieldBlocks.bc S.toDomSeq z, SFBounds.bc_mem_detB S z⟩)
  refine ⟨fun μ ↦ ?_, fun κ μ ↦ ?_⟩
  · have h₁ := landauSiteWeight_mul_vectorBlockSpacing_mul_norm_le_landauFieldNorm V
      (WalkFamilies.pfWeight S r y) (H f) μ x
    rw [hw, one_mul] at h₁
    exact h₁.trans hN
  · have h₁ := landauSiteWeight_mul_vectorBlockSpacing_sq_mul_norm_Dfw_le_landauFieldNorm V
      (WalkFamilies.pfWeight S r y) (H f) κ μ x
    rw [hw, one_mul] at h₁
    exact h₁.trans hN

/-- **The values of a function are bounded by its local Hölder norm**: `w(x) a(x)²‖f_i(x)‖` is at most
the norm of the order `-2`. -/
theorem value_le_landauLocalHolderNorm {ι : Type} [Finite ι] (V : Config N (SequenceAverages.N0 S))
    {w : Bp S → ℝ} (hw : ∀ y, 0 < w y) (β : ℝ)
    (f : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (i : ι)
    (x : Site (SequenceAverages.N0 S)) :
    landauSiteWeight w x * vectorBlockSpacing S x ^ 2 * ‖f i x‖ ≤
      landauLocalHolderNorm V w β (-2) f := by
  obtain ⟨y, hy⟩ : ∃ y : Bp S, y = ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩ :=
    ⟨_, rfl⟩
  have hsc : S.toDomSeq.sc y.1 = S.toDomSeq.sc x := by rw [hy]; exact SmallFieldBlocks.sc_bc S.toDomSeq x
  have ha : 0 < vectorBlockSpacing S x := vectorBlockSpacing_pos S x
  have hay : SequenceAverages.a0 S * aB S y = vectorBlockSpacing S x := by unfold aB vectorBlockSpacing; rw [hsc]
  obtain ⟨A, H, hA, hH, hAH, hval, -⟩ := local_box_envelopes (S := S) V w hw β (-2) f y
  have hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 := by
    rw [hsc, hy]; exact WalkFamilies.dinf_bc_lt (S := S) x
  have h₁ : ‖f i x‖ ≤ A := hval i x hx
  have h₂ : vectorBlockSpacing S x ^ (-2 : ℝ) = (vectorBlockSpacing S x ^ 2)⁻¹ := by
    rw [Real.rpow_neg ha.le, Real.rpow_two]
  rw [hay, h₂] at hAH
  have h₃ : landauSiteWeight w x = w y := by unfold landauSiteWeight; rw [hy]
  rw [h₃]
  calc w y * vectorBlockSpacing S x ^ 2 * ‖f i x‖
      = vectorBlockSpacing S x ^ 2 * (w y * ‖f i x‖) := by ring
    _ ≤ vectorBlockSpacing S x ^ 2 * (w y * (A + H)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hw y).le) (sq_nonneg _)
        exact h₁.trans (le_add_of_nonneg_right hH)
    _ ≤ vectorBlockSpacing S x ^ 2 *
          ((vectorBlockSpacing S x ^ 2)⁻¹ * landauLocalHolderNorm V w β (-2) f) :=
        mul_le_mul_of_nonneg_left hAH (sq_nonneg _)
    _ = landauLocalHolderNorm V w β (-2) f := mul_inv_cancel_left₀ (pow_pos ha 2).ne' _

/-- The weighted distance of a site from the centre of its block is at most `4L`. -/
theorem dF_bc_le (hRM : (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (x : Site (SequenceAverages.N0 S)) :
    S.dF x (SmallFieldBlocks.bc S.toDomSeq x) ≤ 4 * S.L := by
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hx : (Blocks.dinf x (SmallFieldBlocks.bc S.toDomSeq x) : ℝ) < 1 * (S.L : ℝ) ^ S.toDomSeq.sc x := by
    rw [one_mul]; exact_mod_cast WalkFamilies.dinf_bc_lt (S := S) x
  refine (S.dF_le_near (c := 1) (by rwa [one_mul]) x (SmallFieldBlocks.bc S.toDomSeq x) hx).trans ?_
  have h₁ : (Blocks.d1 x (SmallFieldBlocks.bc S.toDomSeq x) : ℝ) ≤ 4 * (S.L : ℝ) ^ S.toDomSeq.sc x := by
    have h := S.d1_le_four_dinf x (SmallFieldBlocks.bc S.toDomSeq x)
    have h' : (Blocks.d1 x (SmallFieldBlocks.bc S.toDomSeq x) : ℝ) ≤
        4 * (Blocks.dinf x (SmallFieldBlocks.bc S.toDomSeq x) : ℝ) := by exact_mod_cast h
    linarith only [h', hx]
  rw [div_le_iff₀ (by positivity)]
  refine h₁.trans ?_
  have h₂ : (S.L : ℝ) ^ S.toDomSeq.sc x ≤ S.L * (S.L : ℝ) ^ (S.toDomSeq.sc x - 1) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hL₁ (by omega)
  linarith only [h₂]

/-- **The increments of a function along the short paths are bounded by its local Hölder norm** (Core,
`lem:collar-kernels`(iii), the second bound of `eq:base-minimiser`): for a site `x`, a site `x'` at a
distance of at most the spacing at `x`, and a shortest path `γ` from `x` to `x'`, the increment of `f`
along `γ` is bounded by the norm with the weight `e^{-r d(·, y)}` about the block `y` of `x`. If `x'` is at
less than half the spacing, both sites lie in the cube of `y`; otherwise the bounds of the values are
sufficient. -/
theorem increment_le_landauLocalHolderNorm {ι : Type} [Finite ι]
    (hRM : 10 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {r β : ℝ} (hr : 0 ≤ r) (hβ : 0 ≤ β)
    (hβ₁ : β ≤ 1) (V : Config N (SequenceAverages.N0 S))
    (f : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (i : ι)
    {x x' : Site (SequenceAverages.N0 S)} {γ : List (Bond (SequenceAverages.N0 S))} (hne : x ≠ x')
    (hd : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc x) (hγ : Transports.IsShortest x x' γ)
    (hV : ∀ Z : Matrix (Fin N) (Fin N) ℂ, ‖Ad (V.hol γ) Z‖ ≤ 2 * ‖Z‖) :
    vectorBlockSpacing S x ^ 2 * ‖Ad (V.hol γ) (f i x') - f i x‖ ≤
      6 * (S.L : ℝ) ^ 2 * Real.exp (r * (9 * S.L)) *
        ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc x) ^ β *
        landauLocalHolderNorm V (WalkFamilies.pfWeight S r
          ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩) β (-2) f := by
  obtain ⟨y, hy⟩ : ∃ y : Bp S, y = ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩ :=
    ⟨_, rfl⟩
  have hwx : landauSiteWeight (WalkFamilies.pfWeight S r y) x = 1 := hy ▸ landauSiteWeight_pfWeight_self r x
  rw [← hy]
  have hw : ∀ z, 0 < WalkFamilies.pfWeight S r y z := fun z ↦ Real.exp_pos _
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = landauLocalHolderNorm V (WalkFamilies.pfWeight S r y) β (-2) f := ⟨_, rfl⟩
  have hn₀ : 0 ≤ n := by
    have h := value_le_landauLocalHolderNorm (S := S) V hw β f i x
    rw [hwx, one_mul, ← hn] at h
    exact (mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans h
  rw [← hn]
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL₀ : (0 : ℝ) < S.L := one_pos.trans_le hL₁
  have ha : 0 < vectorBlockSpacing S x := vectorBlockSpacing_pos S x
  have ha' : 0 < vectorBlockSpacing S x' := vectorBlockSpacing_pos S x'
  have hE : 1 ≤ Real.exp (r * (9 * S.L)) := Real.one_le_exp (by positivity)
  have hsc : S.toDomSeq.sc y.1 = S.toDomSeq.sc x := by rw [hy]; exact SmallFieldBlocks.sc_bc S.toDomSeq x
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ S.toDomSeq.sc x := pow_pos hL₀ _
  have hϱ₀ : 0 ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc x) ^ β := by positivity
  by_cases hnear : 2 * Blocks.d1 x x' < S.L ^ S.toDomSeq.sc x
  · -- both sites lie in the cube of `y`
    have hhalf := Blocks.two_half_add_one S.L_odd (S.toDomSeq.sc x)
    have hxy : Blocks.dinf x y.1 ≤ Blocks.half S.L (S.toDomSeq.sc x) := by
      rw [hy]; exact WalkFamilies.dinf_bc_le (S := S) x
    have hx'y : Blocks.dinf x' y.1 ≤ Blocks.d1 x x' + Blocks.half S.L (S.toDomSeq.sc x) := by
      refine (Blocks.dinf_triangle x' x y.1).trans (Nat.add_le_add ?_ hxy)
      rw [Blocks.dinf_comm]; exact Blocks.dinf_le_d1 x x'
    obtain ⟨A, H, hA, hH, hAH, -, hinc⟩ :=
      local_box_envelopes (S := S) V (WalkFamilies.pfWeight S r y) hw β (-2) f y
    have h₁ : ‖Ad (V.hol γ) (f i x') - f i x‖ ≤
        ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc x) ^ β * H := by
      have h := hinc i x x' γ (by rw [hsc]; omega) (by rw [hsc]; omega) hne (by rw [hsc]; exact hd) hγ
      unfold aB at h
      rwa [hsc] at h
    have hay : SequenceAverages.a0 S * aB S y = vectorBlockSpacing S x := by unfold aB vectorBlockSpacing; rw [hsc]
    have hwy : WalkFamilies.pfWeight S r y y = 1 := by
      unfold WalkFamilies.pfWeight dB
      rw [SeqDom.dF_self, mul_zero, neg_zero, Real.exp_zero]
    rw [hay, hwy, one_mul, Real.rpow_neg ha.le, Real.rpow_two, ← hn] at hAH
    have hH' : vectorBlockSpacing S x ^ 2 * H ≤ n := by
      calc vectorBlockSpacing S x ^ 2 * H ≤ vectorBlockSpacing S x ^ 2 * (A + H) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA) (sq_nonneg _)
        _ ≤ vectorBlockSpacing S x ^ 2 * ((vectorBlockSpacing S x ^ 2)⁻¹ * n) :=
            mul_le_mul_of_nonneg_left hAH (sq_nonneg _)
        _ = n := mul_inv_cancel_left₀ (pow_pos ha 2).ne' _
    have hc : 1 ≤ 6 * (S.L : ℝ) ^ 2 * Real.exp (r * (9 * S.L)) := by
      have h₂ : 1 ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ hL₁
      exact one_le_mul_of_one_le_of_one_le (by linarith only [h₂]) hE
    calc vectorBlockSpacing S x ^ 2 * ‖Ad (V.hol γ) (f i x') - f i x‖
        ≤ vectorBlockSpacing S x ^ 2 *
            (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc x) ^ β * H) :=
          mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
      _ = 1 * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc x) ^ β *
            (vectorBlockSpacing S x ^ 2 * H) := by ring
      _ ≤ 6 * (S.L : ℝ) ^ 2 * Real.exp (r * (9 * S.L)) *
            ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc x) ^ β * n :=
          mul_le_mul (mul_le_mul_of_nonneg_right hc hϱ₀) hH' (by positivity) (by positivity)
  · -- the distance is at least half the spacing
    have hd' : (Blocks.d1 x x' : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc x := by exact_mod_cast hd
    have hϱ : 1 / 2 ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc x) ^ β := by
      have h₁ : (S.L : ℝ) ^ S.toDomSeq.sc x ≤ 2 * (Blocks.d1 x x' : ℝ) := by
        exact_mod_cast not_lt.1 hnear
      have h₂ : 1 / 2 ≤ (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc x := by
        rw [le_div_iff₀ hLj]; linarith only [h₁]
      have h₃ : (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc x ≤ 1 := (div_le_one hLj).2 hd'
      calc (1 / 2 : ℝ) ≤ (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc x := h₂
        _ = ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc x) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc x) ^ β :=
          Real.rpow_le_rpow_of_exponent_ge (by linarith only [h₂]) h₃ hβ₁
    have hRM₁ : (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by linarith only [hRM, hL₀]
    have hdF : S.dF x x' ≤ S.L := by
      have hx : (Blocks.dinf x x' : ℝ) < 2 * (S.L : ℝ) ^ S.toDomSeq.sc x := by
        have h : (Blocks.dinf x x' : ℝ) ≤ (Blocks.d1 x x' : ℝ) := by exact_mod_cast Blocks.dinf_le_d1 x x'
        linarith only [h, hd', hLj]
      refine (S.dF_le_near (c := 2) (by linarith only [hRM, hL₀]) x x' hx).trans ?_
      rw [div_le_iff₀ (by positivity)]
      refine hd'.trans ?_
      rw [← pow_succ']; exact pow_le_pow_right₀ hL₁ (by omega)
    have hscale : S.toDomSeq.sc x ≤ S.toDomSeq.sc x' + 1 := by
      refine WalkFamilies.sc_le_succ_of_dF (S := S) (x := x') (x' := x) ?_
      rw [SeqDom.dF_comm]; linarith only [hdF, hRM, hL₀]
    have hspac : vectorBlockSpacing S x ≤ S.L * vectorBlockSpacing S x' := by
      unfold vectorBlockSpacing
      have h : (S.L : ℝ) ^ S.toDomSeq.sc x ≤ S.L * (S.L : ℝ) ^ S.toDomSeq.sc x' := by
        rw [← pow_succ']; exact pow_le_pow_right₀ hL₁ hscale
      calc SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc x ≤ SequenceAverages.a0 S * (S.L * (S.L : ℝ) ^ S.toDomSeq.sc x') :=
            mul_le_mul_of_nonneg_left h (SequenceAverages.a0_pos S).le
        _ = S.L * (SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc x') := by ring
    have hwx' : 1 ≤ Real.exp (r * (9 * S.L)) * landauSiteWeight (WalkFamilies.pfWeight S r y) x' := by
      unfold landauSiteWeight WalkFamilies.pfWeight dB
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h₁ : S.dF (SmallFieldBlocks.bc S.toDomSeq x') y.1 ≤ 9 * S.L := by
        have h₂ := S.dF_triangle (SmallFieldBlocks.bc S.toDomSeq x') x' y.1
        have h₃ := S.dF_triangle x' x y.1
        have h₄ := dF_bc_le (S := S) hRM₁ x'
        have h₅ : S.dF x y.1 ≤ 4 * S.L := by rw [hy]; exact dF_bc_le (S := S) hRM₁ x
        rw [SeqDom.dF_comm] at h₄
        rw [SeqDom.dF_comm S x' x] at h₃
        linarith only [h₂, h₃, h₄, h₅, hdF]
      have h₆ := mul_le_mul_of_nonneg_left h₁ hr
      linarith only [h₆]
    have hvx : vectorBlockSpacing S x ^ 2 * ‖f i x‖ ≤ n := by
      have h := value_le_landauLocalHolderNorm (S := S) V hw β f i x
      rwa [hwx, one_mul, ← hn] at h
    have hvx' : vectorBlockSpacing S x ^ 2 * ‖f i x'‖ ≤
        (S.L : ℝ) ^ 2 * Real.exp (r * (9 * S.L)) * n := by
      have h := value_le_landauLocalHolderNorm (S := S) V hw β f i x'
      rw [← hn] at h
      calc vectorBlockSpacing S x ^ 2 * ‖f i x'‖
          ≤ (S.L * vectorBlockSpacing S x') ^ 2 * ‖f i x'‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hspac 2) (norm_nonneg _)
        _ = 1 * ((S.L : ℝ) ^ 2 * (vectorBlockSpacing S x' ^ 2 * ‖f i x'‖)) := by ring
        _ ≤ Real.exp (r * (9 * S.L)) * landauSiteWeight (WalkFamilies.pfWeight S r y) x' *
              ((S.L : ℝ) ^ 2 * (vectorBlockSpacing S x' ^ 2 * ‖f i x'‖)) :=
            mul_le_mul_of_nonneg_right hwx' (by positivity)
        _ = (S.L : ℝ) ^ 2 * Real.exp (r * (9 * S.L)) *
              (landauSiteWeight (WalkFamilies.pfWeight S r y) x' * vectorBlockSpacing S x' ^ 2 *
                ‖f i x'‖) := by ring
        _ ≤ (S.L : ℝ) ^ 2 * Real.exp (r * (9 * S.L)) * n := mul_le_mul_of_nonneg_left h (by positivity)
    have hK : 1 ≤ (S.L : ℝ) ^ 2 * Real.exp (r * (9 * S.L)) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL₁) hE
    have hn' : n ≤ (S.L : ℝ) ^ 2 * Real.exp (r * (9 * S.L)) * n := le_mul_of_one_le_left hn₀ hK
    calc vectorBlockSpacing S x ^ 2 * ‖Ad (V.hol γ) (f i x') - f i x‖
        ≤ vectorBlockSpacing S x ^ 2 * (2 * ‖f i x'‖ + ‖f i x‖) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_left (hV (f i x')) _))
            (sq_nonneg _)
      _ = 2 * (vectorBlockSpacing S x ^ 2 * ‖f i x'‖) + vectorBlockSpacing S x ^ 2 * ‖f i x‖ := by ring
      _ ≤ 6 * ((S.L : ℝ) ^ 2 * Real.exp (r * (9 * S.L)) * n) * (1 / 2) := by
          linarith only [hvx, hvx', hn']
      _ ≤ 6 * ((S.L : ℝ) ^ 2 * Real.exp (r * (9 * S.L)) * n) *
            ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc x) ^ β :=
          mul_le_mul_of_nonneg_left hϱ (by positivity)
      _ = 6 * (S.L : ℝ) ^ 2 * Real.exp (r * (9 * S.L)) *
            ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc x) ^ β * n := by ring

/-- **The weighted norm of a source which is seen from a site**: if `a(z)^k‖f_i(z)‖ ≤ m e^{κ d(x, z)}` with
`κ ≤ r`, then the norm of the order `-k` with the weight `e^{-r d(·, y)}` about the block `y` of `x` is at most
`e^{8Lκ} m`. In the proof of Core, `lem:collar-response`, the sources have bounds of this form. -/
theorem landauValueNorm_pfWeight_le {ι : Type*} [Nonempty ι]
    (hRM : (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {r κ m : ℝ} (hκ : 0 ≤ κ) (hκr : κ ≤ r) (hm : 0 ≤ m)
    (k : ℕ) (x : Site (SequenceAverages.N0 S))
    {f : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
    (hf : ∀ i z, vectorBlockSpacing S z ^ k * ‖f i z‖ ≤ m * Real.exp (κ * S.dF x z)) :
    landauValueNorm (WalkFamilies.pfWeight S r
        ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩) (-(k : ℝ)) f ≤
      Real.exp (κ * (8 * S.L)) * m := by
  refine landauValueNorm_le _ (-(k : ℝ)) f fun i z ↦ ?_
  rw [neg_neg, Real.rpow_natCast, mul_assoc]
  have hw : landauSiteWeight (WalkFamilies.pfWeight S r
      ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩) z =
      Real.exp (-(r * S.dF (SmallFieldBlocks.bc S.toDomSeq z) (SmallFieldBlocks.bc S.toDomSeq x))) := rfl
  have hd : S.dF x z ≤ 8 * S.L +
      S.dF (SmallFieldBlocks.bc S.toDomSeq z) (SmallFieldBlocks.bc S.toDomSeq x) := by
    have h₁ := S.dF_triangle x (SmallFieldBlocks.bc S.toDomSeq x) z
    have h₂ := S.dF_triangle (SmallFieldBlocks.bc S.toDomSeq x) (SmallFieldBlocks.bc S.toDomSeq z) z
    have h₃ := dF_bc_le (S := S) hRM x
    have h₄ := dF_bc_le (S := S) hRM z
    rw [SeqDom.dF_comm] at h₄
    rw [SeqDom.dF_comm S (SmallFieldBlocks.bc S.toDomSeq x) (SmallFieldBlocks.bc S.toDomSeq z)] at h₂
    linarith only [h₁, h₂, h₃, h₄]
  have hD : 0 ≤ S.dF (SmallFieldBlocks.bc S.toDomSeq z) (SmallFieldBlocks.bc S.toDomSeq x) :=
    S.dF_nonneg _ _
  rw [hw]
  refine (mul_le_mul_of_nonneg_left (hf i z) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add, mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hm
  have h₅ := mul_le_mul_of_nonneg_left hd hκ
  have h₆ := mul_le_mul_of_nonneg_right hκr hD
  linarith only [h₅, h₆]

/-- **The bounds at a site from the weighted norm of a response**: if the field norm of `u` and the local
Hölder norm of its first differences, with the weight `e^{-r d(·, y)}` about the block `y` of `x`, are together
at most `M`, then `a‖u(x)‖` and `a²‖(∇u)(x)‖` are at most `M`, and the increments of the first differences along
the shortest paths from `x` of a length of at most the spacing `a` are bounded as in
`increment_le_landauLocalHolderNorm`. -/
theorem bounds_of_responseNorm_le (hRM : 10 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {r β M : ℝ}
    (hr : 0 ≤ r) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (V : Config N (SequenceAverages.N0 S))
    (u : Form1 N (SequenceAverages.N0 S)) (x : Site (SequenceAverages.N0 S))
    (h : retainedDivergenceOperatorResponseNorm V (WalkFamilies.pfWeight S r
      ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩) β u ≤ M) :
    (∀ μ, vectorBlockSpacing S x * ‖u μ x‖ ≤ M) ∧
    (∀ κ μ, vectorBlockSpacing S x ^ 2 * ‖Dfw (PairConcrete.aC S) V κ (u μ) x‖ ≤ M) ∧
    ∀ κ μ (x' : Site (SequenceAverages.N0 S)) (γ : List (Bond (SequenceAverages.N0 S))), x ≠ x' →
      Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc x → Transports.IsShortest x x' γ →
      (∀ Z : Matrix (Fin N) (Fin N) ℂ, ‖Ad (V.hol γ) Z‖ ≤ 2 * ‖Z‖) →
      vectorBlockSpacing S x ^ 2 * ‖Ad (V.hol γ) (Dfw (PairConcrete.aC S) V κ (u μ) x') -
          Dfw (PairConcrete.aC S) V κ (u μ) x‖ ≤
        6 * (S.L : ℝ) ^ 2 * Real.exp (r * (9 * S.L)) *
          ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc x) ^ β * M := by
  have hself := landauSiteWeight_pfWeight_self (S := S) r x
  obtain ⟨w, hw⟩ : ∃ w : Bp S → ℝ, w = WalkFamilies.pfWeight S r
    ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩ := ⟨_, rfl⟩
  have hinc := fun (κ μ : Fin 4) (x' : Site (SequenceAverages.N0 S))
      (γ : List (Bond (SequenceAverages.N0 S))) (h₁ : x ≠ x')
      (h₂ : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc x) (h₃ : Transports.IsShortest x x' γ)
      (h₄ : ∀ Z : Matrix (Fin N) (Fin N) ℂ, ‖Ad (V.hol γ) Z‖ ≤ 2 * ‖Z‖) ↦
    increment_le_landauLocalHolderNorm (S := S) hRM hr hβ hβ₁ V
      (fun i : Fin 4 × Fin 4 ↦ Dfw (PairConcrete.aC S) V i.1 (u i.2)) (κ, μ) h₁ h₂ h₃ h₄
  rw [← hw] at h hself hinc
  have hw₀ : ∀ y, 0 < w y := fun y ↦ hw ▸ Real.exp_pos _
  have hF : 0 ≤ landauFieldNorm V w u := landauFieldNorm_nonneg V w (fun y ↦ (hw₀ y).le) u
  have hG : 0 ≤ retainedDivergenceOperatorGradientNorm V w β u := by
    have h₁ := value_le_landauLocalHolderNorm (S := S) V hw₀ β
      (fun i : Fin 4 × Fin 4 ↦ Dfw (PairConcrete.aC S) V i.1 (u i.2)) (0, 0) x
    rw [hself, one_mul] at h₁
    exact (mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans h₁
  unfold retainedDivergenceOperatorResponseNorm at h
  refine ⟨fun μ ↦ ?_, fun κ μ ↦ ?_, fun κ μ x' γ h₁ h₂ h₃ h₄ ↦ (hinc κ μ x' γ h₁ h₂ h₃ h₄).trans ?_⟩
  · have h₁ := landauSiteWeight_mul_vectorBlockSpacing_mul_norm_le_landauFieldNorm V w u μ x
    rw [hself, one_mul] at h₁
    linarith only [h₁, h, hG]
  · have h₁ := landauSiteWeight_mul_vectorBlockSpacing_sq_mul_norm_Dfw_le_landauFieldNorm V w u κ μ x
    rw [hself, one_mul] at h₁
    linarith only [h₁, h, hG]
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    change retainedDivergenceOperatorGradientNorm V w β u ≤ M
    linarith only [h, hF]

/-- **A function is bounded by `m` in the local Hölder sense, seen from the site `x`**, with the exponent `β`
and the rate `κ`: on the cube of every block `y`, with the spacing `a(y)`, there are a bound `A` of the values
and a bound `H` of the increments along the shortest paths, in units of the spacing, with
`a(y)²(A + H) ≤ m e^{κ d(x, y)}`. This is the form of the bounds of `⟨λ⟩_β` in the proof of Core,
`lem:collar-response`. -/
def IsHolderSeen {ι : Type} (V : Config N (SequenceAverages.N0 S)) (x : Site (SequenceAverages.N0 S))
    (β κ m : ℝ) (f : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ y : Bp S, ∃ A H : ℝ, 0 ≤ A ∧ 0 ≤ H ∧
    (∀ i z, Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1 → ‖f i z‖ ≤ A) ∧
    (∀ i z z' (γ : List (Bond (SequenceAverages.N0 S))), Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1 →
      Blocks.dinf z' y.1 < S.L ^ S.toDomSeq.sc y.1 → z ≠ z' → Blocks.d1 z z' ≤ S.L ^ S.toDomSeq.sc y.1 →
      Transports.IsShortest z z' γ →
      ‖Ad (V.hol γ) (f i z') - f i z‖ ≤ ((Blocks.d1 z z' : ℝ) / aB S y) ^ β * H) ∧
    (SequenceAverages.a0 S * aB S y) ^ 2 * (A + H) ≤ m * Real.exp (κ * S.dF x y.1)

/-- The local Hölder norm of a function which is seen from a site, with the weight about its block. -/
theorem IsHolderSeen.landauLocalHolderNorm_le {ι : Type} [Finite ι]
    {V : Config N (SequenceAverages.N0 S)} {x : Site (SequenceAverages.N0 S)} {β κ m r : ℝ}
    {f : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (h : IsHolderSeen V x β κ m f)
    (hRM : (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hκ : 0 ≤ κ) (hκr : κ ≤ r) (hm : 0 ≤ m) :
    landauLocalHolderNorm V (WalkFamilies.pfWeight S r
        ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩) β (-2) f ≤
      Real.exp (κ * (4 * S.L)) * m := by
  choose A H hA hH hval hinc htot using h
  refine retained_local_holder_norm_le V _ (fun y ↦ (Real.exp_pos _).le) β (-2) f A H _ hA hH hval hinc
    fun y ↦ ?_
  have ha : 0 < SequenceAverages.a0 S * aB S y := mul_pos (SequenceAverages.a0_pos S)
    (aB_pos S y)
  have hw : dB S y ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩ =
      S.dF y.1 (SmallFieldBlocks.bc S.toDomSeq x) := rfl
  have hd : S.dF x y.1 ≤ 4 * S.L + S.dF y.1 (SmallFieldBlocks.bc S.toDomSeq x) := by
    have h₁ := S.dF_triangle x (SmallFieldBlocks.bc S.toDomSeq x) y.1
    have h₃ := dF_bc_le (S := S) hRM x
    rw [SeqDom.dF_comm S (SmallFieldBlocks.bc S.toDomSeq x) y.1] at h₁
    linarith only [h₁, h₃]
  have hD : 0 ≤ S.dF y.1 (SmallFieldBlocks.bc S.toDomSeq x) := S.dF_nonneg _ _
  rw [neg_neg, Real.rpow_two, mul_assoc, hw]
  refine (mul_le_mul_of_nonneg_left (htot y) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add, mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hm
  have h₅ := mul_le_mul_of_nonneg_left hd hκ
  have h₆ := mul_le_mul_of_nonneg_right hκr hD
  linarith only [h₅, h₆]

end CoreLean.WilsonLoop
