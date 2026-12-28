module

public import CoreLean.RetainedUnitPoincare
public import CoreLean.RetainedUnitCurrent
public import CoreLean.RetainedPairOperatorsStatement
public import CoreLean.RetainedLandauOperatorsLocalGeometry
public import CoreLean.RetainedLandauOperatorsMinimiserBounds
public import CoreLean.ParamFinalA

@[expose] public section

/-! # `thm:unit-lattice`(i) on a support: the bounds of the operators in the weighted norms

The operators at the background of a support are bounded in the weighted norms of `lem:retained-pair-operators`
(`RetainedPairGreenBound`, `RetainedPairMinimiserBound`, `RetainedPairQuadraticBounds`). The proof of
`thm:unit-lattice`(i) uses them in three forms, which are derived here with the weight `e^{-rd(·, y)}`:
* `green_cell_le_weighted` : the test of Schur for the Green operator;
* `vertex_of_quadratic` : the vertex bound of `Δ^{(2)}` over the blocks within `5L`;
* `column_of_minimiser` : the columns of the minimiser. -/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkLocal

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem le_landauValueNorm {S : SeqDom} {ι : Type*} [Fintype ι] (w : Bp S → ℝ) (σ : ℝ)
    (f : ι → Site (SequenceAverages.N0 S) → Mat) (i : ι) (x : Site (SequenceAverages.N0 S)) :
    landauSiteWeight w x * vectorBlockSpacing S x ^ (-σ) * ‖f i x‖ ≤ landauValueNorm w σ f := by
  have hset : {t | ∃ i x, t = landauSiteWeight w x * vectorBlockSpacing S x ^ (-σ) * ‖f i x‖} =
      Set.range (fun p : ι × Site (SequenceAverages.N0 S) =>
        landauSiteWeight w p.2 * vectorBlockSpacing S p.2 ^ (-σ) * ‖f p.1 p.2‖) := by
    ext t
    constructor
    · rintro ⟨i, x, rfl⟩; exact ⟨(i, x), rfl⟩
    · rintro ⟨⟨i, x⟩, rfl⟩; exact ⟨i, x, rfl⟩
  unfold landauValueNorm
  rw [hset]
  exact le_csSup (Set.finite_range _).bddAbove ⟨(i, x), rfl⟩

end CoreLean.RetainedSmallField

namespace CoreLean
namespace RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators ConcretePairing WalkLocal WalkFamilies
  RetainedSmallField BlockFormDirichlet

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

omit [NeZero N] in
/-- The weight `e^{-rd(·, y)}` at a site of the block of `p`. -/
lemma siteWeight_pf (S : SeqDom) (r : ℝ) (y p : Bp S) {x : Site (SequenceAverages.N0 S)} (hx : x ∈ blockC S p) :
    landauSiteWeight (pfWeight S r y) x = Real.exp (-(r * dB S p y)) := by
  have e : (⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩ : Bp S) = p :=
    Subtype.ext (bc_eq_of_mem_blockC S p hx)
  unfold landauSiteWeight pfWeight
  rw [e]

/-- The value at a site of the block of `y` in the norm with the weight `e^{-rd(·, y)}`. -/
lemma value_le_of_fieldNorm (S : SeqDom) (V : Config N (SequenceAverages.N0 S)) {r : ℝ} (y : Bp S) (A : Forms[S])
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ blockC S y) (i : Fin 4) :
    a0 S * aB S y * ‖A i x‖ ≤ landauFieldNorm V (pfWeight S r y) A := by
  have h := le_landauValueNorm (pfWeight S r y) (-1) A i x
  have hd : dB S y y = 0 := S.dF_self y.1
  rw [siteWeight_pf S r y y hx, hd, mul_zero, neg_zero, Real.exp_zero, one_mul, neg_neg, Real.rpow_one,
    vectorBlockSpacing_of_mem S y hx] at h
  exact h.trans (le_max_left _ _)

/-- **The test of Schur for a Green operator bounded in the weighted norms**, for `3 log L/(RM) ≤ r/2`. -/
theorem green_cell_le_weighted (S : SeqDom) (V : Config N (SequenceAverages.N0 S)) (F : Module.End ℂ (Forms[S]))
    {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hGB : ∀ w : Bp S → ℝ, landauWeightOfRate r w → ∀ f : Forms[S],
      landauFieldNorm V w (F f) ≤ C * landauValueNorm w (-3) f)
    (hε : 3 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ r / 2)
    (hF : ∀ A B, pairForm1 (PairConcrete.aC S) (F A) B = pairForm1 (PairConcrete.aC S) A (F B))
    {c : ℝ} (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(r / 2 * dB S y z)) ≤ c) (u : Forms[S]) :
    ‖∑ x, ∑ i, ntr (u i x * F u i x)‖ ≤
      (N : ℝ) ^ 2 * (C * (S.L : ℝ) ^ 3 * c) * ∑ x, vectorBlockSpacing S x ^ 2 * ∑ i, hs2 (u i x) := by
  classical
  have hL0 : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  have hK : 0 ≤ C * (S.L : ℝ) ^ 3 := mul_nonneg hC (pow_nonneg hL0 3)
  have hdB (y z : Bp S) : dB S y z = dB S z y := S.dF_comm _ _
  have h := UnitSchur.cell_quadratic_le F (sym_sum_of_pairForm1 S F hF) (blockC S) (blockC_partition S)
    (fun y => a0 S * aB S y) (fun y p => C * (S.L : ℝ) ^ 3 * Real.exp (-(r / 2 * dB S y p)))
    (fun _ _ => mul_nonneg hK (Real.exp_pos _).le) ?_ (c := C * (S.L : ℝ) ^ 3 * c) ?_ ?_ u
  · rwa [sum_blocks_spacing S 2 (fun x => ∑ i, hs2 (u i x))] at h
  · intro p q f M hf hfs x hx i
    have hM : 0 ≤ M := (norm_nonneg _).trans (hf i x)
    have hp : 0 < a0 S * aB S p := mul_pos (a0_pos S) (aB_pos S p)
    have hq : 0 < a0 S * aB S q := mul_pos (a0_pos S) (aB_pos S q)
    have h1 := value_le_of_fieldNorm (r := r) S V p (F f) hx i
    have h2 := hGB _ (pfWeight_rate hr p) f
    -- the source lies in the block of `q`
    have h3 : landauValueNorm (pfWeight S r p) (-3) f ≤ Real.exp (-(r * dB S q p)) * (a0 S * aB S q) ^ 3 * M := by
      refine landauValueNorm_le _ _ _ fun j z => ?_
      by_cases hz : z ∈ blockC S q
      · rw [siteWeight_pf S r p q hz, vectorBlockSpacing_of_mem S q hz, neg_neg,
          show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left (hf j z) (mul_nonneg (Real.exp_pos _).le (pow_nonneg hq.le 3))
      · rw [hfs j z hz, norm_zero, mul_zero]
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hq.le 3)) hM
    -- the units of the two blocks
    obtain ⟨ε, hεd⟩ : ∃ ε, ε = Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) := ⟨_, rfl⟩
    rw [← hεd] at hε
    have h4 : a0 S * aB S q ≤ S.L * Real.exp (ε * dB S p q) * (a0 S * aB S p) := by
      have h := mul_le_mul_of_nonneg_left (aB_up S p q) (a0_pos S).le
      rw [← hεd] at h
      exact h.trans_eq (by ring)
    have h5 : (a0 S * aB S q) ^ 3 ≤ (S.L : ℝ) ^ 3 * Real.exp (3 * ε * dB S p q) * (a0 S * aB S p) ^ 3 := by
      refine (pow_le_pow_left₀ hq.le h4 3).trans_eq ?_
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
      congr 3
      push_cast; ring
    have h6 : Real.exp (-(r * dB S q p)) * Real.exp (3 * ε * dB S p q) ≤ Real.exp (-(r / 2 * dB S p q)) := by
      rw [← Real.exp_add, hdB q p]
      refine Real.exp_le_exp.2 ?_
      have h := mul_le_mul_of_nonneg_right hε (dB_nonneg S p q)
      linarith only [h]
    have h7 : a0 S * aB S p * ‖F f i x‖ ≤
        a0 S * aB S p * (C * (S.L : ℝ) ^ 3 * Real.exp (-(r / 2 * dB S p q)) * (a0 S * aB S p) ^ 2 * M) := by
      calc a0 S * aB S p * ‖F f i x‖
          ≤ C * (Real.exp (-(r * dB S q p)) * (a0 S * aB S q) ^ 3 * M) := h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hC))
        _ ≤ C * (Real.exp (-(r * dB S q p)) * ((S.L : ℝ) ^ 3 * Real.exp (3 * ε * dB S p q) * (a0 S * aB S p) ^ 3) * M) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le) hM) hC
        _ = (C * (S.L : ℝ) ^ 3 * (a0 S * aB S p) ^ 3 * M) * (Real.exp (-(r * dB S q p)) * Real.exp (3 * ε * dB S p q)) := by ring
        _ ≤ (C * (S.L : ℝ) ^ 3 * (a0 S * aB S p) ^ 3 * M) * Real.exp (-(r / 2 * dB S p q)) :=
            mul_le_mul_of_nonneg_left h6 (mul_nonneg (mul_nonneg hK (pow_nonneg hp.le 3)) hM)
        _ = _ := by ring
    exact le_of_mul_le_mul_left h7 hp
  · intro p
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum p) hK
  · intro q
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hK
    simpa only [hdB _ q] using hsum q

omit [NeZero N] in
/-- **The vertex bound of `Δ^{(2)}` over the blocks within `5L`**, from the bound over the supports of the averages. -/
theorem vertex_of_quadratic (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) (D : Module.End ℂ (Forms[S])) {δ B γ : ℝ}
    (hRM : 5 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hD : RetainedPairQuadraticBounds ΩD D δ B γ)
    (y : Bp S) (i : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ blockC S y) (A : Forms[S]) (M : ℝ) (hM : 0 ≤ M)
    (hA : ∀ (p : Bp S) j z, dB S y p ≤ 5 * S.L → z ∈ blockC S p → ‖A j z‖ ≤ M) :
    ‖D A i x‖ ≤ B * γ * (a0 S * aB S y)⁻¹ ^ 2 * M := by
  have h := hD.1 A i x M hM fun c hc b hb => ?_
  · rwa [vectorBlockSpacing_of_mem S y hx] at h
  · have h1 := retained_landau_layerSupport_block_distance hRM hc hb
    rw [bc_eq_of_mem_blockC S y hx] at h1
    exact hA ⟨SmallFieldBlocks.bc S.toDomSeq b.1, SFBounds.bc_mem_detB S b.1⟩ b.2 b.1 h1 (SFBounds.mem_blk_bc S b.1)

open Classical in
/-- **The columns of the minimiser** from its bound in the weighted norms: for a retained layer bond `p`,
`‖(Hδ_pZ)(x)‖ ≤ BL²e^{-(θ/4)d(y, y_p)}‖Z‖` for `x ∈ Δ(y)`, when `log L/(RM) ≤ θ/4`. -/
theorem column_of_minimiser (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (H : (LBond S → Mat) →ₗ[ℂ] Forms[S]) {θ B : ℝ} (hθ : 0 ≤ θ) (hB : 0 ≤ B)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hε : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ θ / 4)
    (hH : RetainedPairMinimiserBound ΩD V H θ B) (p : retainedLayerBonds S ΩD) (Z : Mat)
    (y : Bp S) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ blockC S y) (i : Fin 4) :
    ‖H (Pi.single p.val Z) i x‖ ≤
      B * (S.L : ℝ) ^ 2 * Real.exp (-(θ / 4 * dB S y (layerInitialCenter p.val))) * ‖Z‖ := by
  have hL0 : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  have hac : 0 < p.val.ac := p.val.ac_pos
  have hy : 0 < a0 S * aB S y := mul_pos (a0_pos S) (aB_pos S y)
  obtain ⟨d, hd⟩ : ∃ d, d = dB S y (layerInitialCenter p.val) := ⟨_, rfl⟩
  have hd' : dB S (layerInitialCenter p.val) y = d := (S.dF_comm _ _).trans hd.symm
  have hd0 : 0 ≤ d := hd ▸ dB_nonneg S y _
  have hext : extendLayerData S (Pi.single p Z) = Pi.single p.val Z := by
    funext c
    unfold extendLayerData
    split_ifs with hc
    · by_cases h : c = p.val
      · subst h; simp
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' => h (congrArg Subtype.val h')]
    · rw [Pi.single_eq_of_ne fun h : c = p.val => hc (h ▸ p.2)]
  have h1 := hH (pfWeight S (θ / 2) y) (θ / 2) (by linarith only [hθ]) le_rfl (pfWeight_rate (by linarith only [hθ]) y)
    (Pi.single p Z) (Real.exp (-(θ / 2 * d)) * p.val.ac * ‖Z‖)
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le hac.le) (norm_nonneg _)) fun c => by
      by_cases h : c = p
      · subst h
        rw [Pi.single_eq_same]
        unfold retainedAverageLayerWeight pfWeight
        rw [hd', neg_neg, Real.rpow_one]
      · rw [Pi.single_eq_of_ne h, norm_zero, mul_zero]
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hac.le) (norm_nonneg _)
  rw [hext] at h1
  have h2 := (value_le_of_fieldNorm (r := θ / 2) S V y (H (Pi.single p.val Z)) hx i).trans h1
  -- the units of the bond and of the block of `x`
  have h3 : p.val.ac ≤ (S.L : ℝ) ^ 2 * Real.exp (θ / 4 * d) * (a0 S * aB S y) := by
    have h := mul_le_mul_of_nonneg_left (aB_up S y (layerInitialCenter p.val)) (a0_pos S).le
    rw [← hd] at h
    have he : Real.exp (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * d) ≤ Real.exp (θ / 4 * d) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hε hd0)
    calc p.val.ac ≤ S.L * (a0 S * aB S (layerInitialCenter p.val)) := retained_landau_layerSpacing_le hRM p.val
      _ ≤ S.L * (a0 S * (S.L * aB S y * Real.exp (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * d))) :=
          mul_le_mul_of_nonneg_left h hL0
      _ = (S.L : ℝ) ^ 2 * (a0 S * aB S y) * Real.exp (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * d) := by ring
      _ ≤ (S.L : ℝ) ^ 2 * (a0 S * aB S y) * Real.exp (θ / 4 * d) :=
          mul_le_mul_of_nonneg_left he (mul_nonneg (pow_nonneg hL0 2) hy.le)
      _ = _ := by ring
  have h4 : Real.exp (-(θ / 2 * d)) * Real.exp (θ / 4 * d) = Real.exp (-(θ / 4 * d)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← hd]
  refine le_of_mul_le_mul_left (h2.trans ?_) hy
  calc B * (Real.exp (-(θ / 2 * d)) * p.val.ac * ‖Z‖)
      ≤ B * (Real.exp (-(θ / 2 * d)) * ((S.L : ℝ) ^ 2 * Real.exp (θ / 4 * d) * (a0 S * aB S y)) * ‖Z‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)
          (norm_nonneg _)) hB
    _ = a0 S * aB S y * (B * (S.L : ℝ) ^ 2 * (Real.exp (-(θ / 2 * d)) * Real.exp (θ / 4 * d)) * ‖Z‖) := by ring
    _ = _ := by rw [h4]

end RetainedUnit
end CoreLean
