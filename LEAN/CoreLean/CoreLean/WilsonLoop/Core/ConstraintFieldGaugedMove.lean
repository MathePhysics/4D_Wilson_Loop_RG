module

public import CoreLean.RetainedLandauConstraintIdentity
public import CoreLean.SFAnalytic
public import CoreLean.WilsonLoop.Core.GaugeFieldCones
public import CoreLean.WilsonLoop.Core.MinimiserDerivativeContinuation
public import CoreLean.WilsonLoop.Core.MoveCones
public import CoreLean.WilsonLoop.Core.StepArgMove

/-!
# The constraint field of a gauged move of a complex base

Let `V = e^{ia₀A}U` be a small complex move of a regular gauge field `U`, and let `w_H` be the
transformation of the gauged move of `V` by `H`.  For small `H` the constraint field of the averages of
`(e^{ia₀H}V)^{w_H}` against those of `V` is the relative average of `H` at `V`, at each bond of a layer;
and the relative average has the derivative `Q(V)` at `H = 0` (Core, `eq:constraint-field`,
`eq:site-factors`, `lem:collar-flow`).  For a gauge field `V` this is
`RetainedGauge.retained_layerConstraintIdentityAt_of_chart`; here the base is complex.

## Main statements

* `CoreLean.RetainedVariational.relativeAverage_row_of_qGood1`: the derivative of the relative average.
* `CoreLean.RetainedVariational.exists_constraintField_gaugedMove`: the identity and the derivative.

## References

* Core `eq:constraint-field`, `eq:site-factors`, `lem:collar-flow`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths PairConcrete
  BlockPaths RetainedGauge RetainedInteriorStraddling RetainedAdmissiblePair LevelsBridge SFBounds
  Filter AxialStraightLattice WalkLocal
open scoped Matrix.Norms.L2Operator Topology

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The relative average at a bond of a layer is holomorphic at zero and has the derivative `Q(V)`**, for
every configuration `V` whose averages are in the domain of the mean below the bond. -/
theorem relativeAverage_row_of_qGood1 [NeZero N] {S : SeqDom} {V : Config N (SequenceAverages.N0 S)} {c : LBond S}
    (hV : SFCov.QGood1 (hS S) S.mT S.k V c.scale c.val.2.2 (crd S c.scale c.val.2.1)) :
    AnalyticAt ℂ (fun H : Form1 N (SequenceAverages.N0 S) ↦ relativeAverage S V H c) 0 ∧
      HasFDerivAt (fun H : Form1 N (SequenceAverages.N0 S) ↦ relativeAverage S V H c)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond S ↦ Matrix (Fin N) (Fin N) ℂ) c).comp
          (Qseq S (fun _ ↦ True) (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V).toContinuousLinearMap)
        0 := by
  obtain ⟨Fam, hFam⟩ : ∃ Fam : ∀ l, Set (Fin 4 × Site (nn (hS S) S.mT S.k l)),
      Fam = fun l ↦ {p | SFCov.QGood1 (hS S) S.mT S.k V l p.1 p.2} := ⟨_, rfl⟩
  have hclosed : LocalLevels.ConeClosed (hS S) S.mT S.k Fam c.scale := by
    rw [hFam]
    intro l hl κ y hy ρ z hz hz'
    exact hy.2.2.2 ρ z ⟨hz, hz'⟩
  have hlocal : ∀ l < c.scale, ∀ κ y, (κ, y) ∈ Fam (l + 1) →
      LocalLevels.AnAt (averaged S V l)
        (up (hS S) S.mT S.k l y) κ (hS S) := by
    rw [hFam]
    intro l hl κ y hy
    obtain ⟨W, hW⟩ : ∃ W : Config N (nn (hS S) S.mT S.k l),
        W = averaged S V l := ⟨_, rfl⟩
    have h₁ := SFAnalytic.relLog_pair_analyticAt (E := ℂ) (fun _ : ℂ ↦ W) (p₀ := 0)
      (fun _ _ ↦ analyticAt_const) (y := up (hS S) S.mT S.k l y) (μ := κ) (h := hS S)
      (by rw [hW]; exact hy.1) (by rw [hW]; exact hy.2.1) (by rw [hW]; exact hy.2.2.1)
    have h₂ : AnalyticAt ℂ (fun B : Form1 N (nn (hS S) S.mT S.k l) ↦ ((0 : ℂ), B)) 0 :=
      analyticAt_const.prod analyticAt_id
    rw [← hW]
    exact AnalyticAt.comp_of_eq
      (g := fun q : ℂ × (Fin 4 → Site (nn (hS S) S.mT S.k l) → Mat) ↦
        RelativeAverage.relLog W q.2 (up (hS S) S.mT S.k l y) κ (hS S))
      (f := fun B : Form1 N (nn (hS S) S.mT S.k l) ↦ ((0 : ℂ), B)) h₁ h₂ rfl
  have htop : (c.val.2.2, crd S c.scale c.val.2.1) ∈ Fam c.scale := by rw [hFam]; exact hV
  have hB := LocalLevels.Bseq_comp_analyticAt (hS S) S.mT S.k (fun _ ↦ True)
    (fun W : (Mat)ˣ ↦ LogM (W : Mat)) V Fam c.scale c.property.1 hclosed hlocal c.scale le_rfl
    c.val.2.2 (crd S c.scale c.val.2.1) htop
  have hD := LocalLevels.Bseq_comp_hasFDerivAt (hS S) S.mT S.k (fun _ ↦ True)
    (fun W : (Mat)ˣ ↦ LogM (W : Mat)) V Fam c.scale c.property.1 hclosed hlocal c.scale le_rfl
    c.val.2.2 (crd S c.scale c.val.2.1) htop
  have hs : AnalyticAt ℂ (fun A : Form1 N (SequenceAverages.N0 S) ↦ aC S • A) 0 :=
    analyticAt_id.fun_const_smul (c := aC S)
  have hc : (c.ac : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.ac_pos.ne'
  have heq : (fun H : Form1 N (SequenceAverages.N0 S) ↦ relativeAverage S V H c) = fun H ↦
      (c.ac : ℂ)⁻¹ • remMap S (fun _ ↦ True) (fun W : (Mat)ˣ ↦ LogM (W : Mat)) V c H := by
    funext H
    rw [← scaledRelativeAverage_eq_remMap, smul_smul, inv_mul_cancel₀ hc, one_smul]
  obtain ⟨B, hBdef⟩ : ∃ B : Form1 N (SequenceAverages.N0 S) → Mat, B = fun A ↦
      Bseq (hS S) S.mT S.k (fun _ ↦ True) (fun W : (Mat)ˣ ↦ LogM (W : Mat)) V A c.scale c.val.2.2
        (crd S c.scale c.val.2.1) := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D : Form1 N (SequenceAverages.N0 S) →L[ℂ] Mat, D =
      LinearMap.toContinuousLinearMap ((((2 * hS S + 1 : ℕ) : ℂ)) ^ c.scale •
        ((LinearMap.proj (crd S c.scale c.val.2.1)) ∘ₗ (LinearMap.proj c.val.2.2) ∘ₗ
          Qcomp (hS S) S.mT S.k (fun _ ↦ True) (fun W : (Mat)ˣ ↦ LogM (W : Mat)) V c.scale)) := ⟨_, rfl⟩
  have hB' : AnalyticAt ℂ B 0 := by rw [hBdef]; exact hB
  have hD' : HasFDerivAt B D (aC S • (0 : Form1 N (SequenceAverages.N0 S))) := by
    rw [smul_zero, hBdef, hDdef]; exact hD
  have hr : remMap S (fun _ ↦ True) (fun W : (Mat)ˣ ↦ LogM (W : Mat)) V c = fun A ↦ B (aC S • A) := by
    rw [hBdef]; rfl
  have h₁ : AnalyticAt ℂ (remMap S (fun _ ↦ True) (fun W : (Mat)ˣ ↦ LogM (W : Mat)) V c) 0 := by
    rw [hr]
    exact AnalyticAt.comp_of_eq (g := B) (f := fun A : Form1 N (SequenceAverages.N0 S) ↦ aC S • A)
      hB' hs (smul_zero _)
  have hS₁ : HasFDerivAt (fun A : Form1 N (SequenceAverages.N0 S) ↦ aC S • A)
      (aC S • ContinuousLinearMap.id ℂ (Form1 N (SequenceAverages.N0 S))) 0 :=
    (aC S • ContinuousLinearMap.id ℂ (Form1 N (SequenceAverages.N0 S))).hasFDerivAt
  have h₂ : HasFDerivAt (remMap S (fun _ ↦ True) (fun W : (Mat)ˣ ↦ LogM (W : Mat)) V c)
      (RemainderLink.Lseq S (fun _ ↦ True) (fun W : (Mat)ˣ ↦ LogM (W : Mat)) V c) 0 := by
    rw [hr]
    refine (HasFDerivAt.comp (g := B) (f := fun A : Form1 N (SequenceAverages.N0 S) ↦ aC S • A)
      0 hD' hS₁).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun H ↦ ?_
    rw [hDdef]
    change ((((2 * hS S + 1 : ℕ) : ℂ)) ^ c.scale • Qcomp (hS S) S.mT S.k (fun _ ↦ True)
      (fun W : (Mat)ˣ ↦ LogM (W : Mat)) V c.scale (aC S • H)) c.val.2.2 (crd S c.scale c.val.2.1) =
      (c.ac : ℂ) • Qcomp (hS S) S.mT S.k (fun _ ↦ True) (fun W : (Mat)ˣ ↦ LogM (W : Mat)) V c.scale H
        c.val.2.2 (crd S c.scale c.val.2.1)
    rw [map_smul, smul_smul, Pi.smul_apply, Pi.smul_apply, RemainderLink.ac_eq]
    rfl
  rw [heq]
  refine ⟨h₁.fun_const_smul, (h₂.const_smul (c.ac : ℂ)⁻¹).congr_fderiv ?_⟩
  refine ContinuousLinearMap.ext fun H ↦ ?_
  change (c.ac : ℂ)⁻¹ • RemainderLink.Lseq S (fun _ ↦ True) (fun W : (Mat)ˣ ↦ LogM (W : Mat)) V c H = _
  rw [RemainderLink.Lseq_apply, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rfl

/-- **The constraint field of a gauged move of a complex base** (Core, `eq:constraint-field`,
`eq:site-factors`, `lem:collar-flow`).  There is a number `c > 0`, which depends on the block size and `G`
only, with the following property.  Let `U` be a gauge field with the bounds `eq:base-setting` with the
constant `α` on a set which contains a support, `L²α ≤ c`, and let `V = e^{ia₀A}U` with `a(x)‖A(x)‖ ≤ s`,
`L s ≤ c`, for the spacing `a(x)` at `x`.  Then, at every bond of a layer, the averages of `V` are in the
domain of the mean; the relative average at `V` has the derivative `Q(V)` at zero; and for small `H` the
constraint field of the averages of the gauged move of `V` by `a₀H`, against the averages of `V`, is the
relative average of `H` at `V`. -/
theorem exists_constraintField_gaugedMove [NeZero N] (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, hS S = h → 2 ≤ S.mT → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ W Z : Set (Site (SequenceAverages.N0 S)), SupportCollar S W → W ⊆ Z →
      ∀ U : Config N (SequenceAverages.N0 S), LatticeKappa.IsGField G U →
      ∀ α s : ℝ, 0 ≤ α → 0 < s → (S.L : ℝ) ^ 2 * α ≤ c → (S.L : ℝ) * s ≤ c →
      WalkLocal.RetainedBaseFieldBounds (S := S) hG Z U α →
      ∀ A : Form1 N (SequenceAverages.N0 S), (∀ μ x, A μ x ∈ G.lieC) →
        (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ s) →
      ∀ c : LBond S,
        SFCov.QGood1 (hS S) S.mT S.k (AverageHolo.moveC U (aC S • A)) c.scale c.val.2.2
          (crd S c.scale c.val.2.1) ∧
        HasFDerivAt (fun H : Form1 N (SequenceAverages.N0 S) ↦
            relativeAverage S (AverageHolo.moveC U (aC S • A)) H c)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond S ↦ Matrix (Fin N) (Fin N) ℂ) c).comp
            (Qseq S (fun _ ↦ True) (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ))
              (AverageHolo.moveC U (aC S • A))).toContinuousLinearMap) 0 ∧
        ∀ᶠ H : Form1 N (SequenceAverages.N0 S) in 𝓝 0,
          constraintField S .mean
              (layerData S (gaugedConfig S (AverageHolo.moveC U (aC S • A)) (aC S • H)))
              (layerData S (AverageHolo.moveC U (aC S • A))) c =
            relativeAverage S (AverageHolo.moveC U (aC S • A)) H c := by
  obtain ⟨cQ, hcQ, hgood⟩ := exists_qGood1_of_move (N := N) G hG hGc h hh
  obtain ⟨δ, C₂, hδ, -, hlev⟩ := admissiblePair_order_levels (N := N) G hGc h hh
  obtain ⟨c₄, -, cS, C₁, C₃, -, -, hcS, -, -, -, -, -, hpair⟩ :=
    retained_admissible_pair_small_fields_of_block_charts (N := N) G hGc h hh (r₀ := 1) one_pos
  refine ⟨min (min cQ δ) (cS / 2), by positivity, ?_⟩
  intro S hSh hmT hRM W Z hW hWZ U hU α s hα hs hαc hsc hB A hA hAs c
  have hc₁ : min (min cQ δ) (cS / 2) ≤ cQ := (min_le_left _ _).trans (min_le_left _ _)
  have hc₂ : min (min cQ δ) (cS / 2) ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have hc₃ : min (min cQ δ) (cS / 2) ≤ cS / 2 := min_le_right _ _
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLp : (0 : ℝ) < S.L := by linarith only [hL₁]
  have ha := SequenceAverages.a0_pos S
  have hsS : s ≤ cS / 2 := by
    have := mul_le_mul_of_nonneg_right hL₁ hs.le
    linarith only [this, hsc, hc₃]
  have hsize (n : ℕ) (hn : n < S.k) : 4 * hS S + 4 ≤ nn (hS S) S.mT S.k n :=
    RetainedInteriorAveragesStep.level_size S hn
  have hsize' (n : ℕ) (hn : n < S.k) : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by
    have := hsize n hn; omega
  obtain ⟨V, hVdef⟩ : ∃ V : Config N (SequenceAverages.N0 S),
      V = AverageHolo.moveC U (aC S • A) := ⟨_, rfl⟩
  -- the spacing of a layer and the spacing at a site
  have hsp {i : ℕ} {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ S.Ω i) {X : Mat} {r : ℝ}
      (hX : vectorBlockSpacing S x * ‖X‖ ≤ r) : sp S.L S.k i * ‖X‖ ≤ r :=
    (mul_le_mul_of_nonneg_right (WilsonLoop.sp_le_vectorBlockSpacing (T := S) hx)
      (norm_nonneg X)).trans hX
  have hc : levelPoint S c.scale (crd S c.scale c.val.2.1) ∈ S.Ω c.scale ∨
      levelPoint S c.scale (crd S c.scale c.val.2.1 + unit _ c.val.2.2) ∈ S.Ω c.scale := by
    have h₁ := levelPoint_step S c.property.1 (crd S c.scale c.val.2.1) c.val.2.2
    have h₂ := levelPoint_crd S c.property.1 c.property.2.1
    have h₃ := c.property.2.2.1
    rw [← h₂] at h₃
    exact h₃.imp id fun h₄ ↦ h₁ ▸ h₄
  have hqg : SFCov.QGood1 (hS S) S.mT S.k V c.scale c.val.2.2 (crd S c.scale c.val.2.1) := by
    refine hgood S hSh hmT W hW hRM U hU α s hα hs (hαc.trans hc₁) (hsc.trans hc₁)
      (fun i μ ν x hμν hx ↦ ?_) A (fun μ x _ _ ↦ hA μ x) (fun i μ x hx _ ↦ hsp hx.1 (hAs μ x)) V
      (fun μ x _ _ ↦ ?_) c.scale c.property.1 _ c.val.2.2 hc
    · rcases le_or_gt i S.k with hi | hi
      · exact hs_plaq_sub_one_le_of_baseFieldBounds hWZ hB hi hx
      · have h₁ := S.mem_toDomSeq_Ω.2 hx.1.1
        rw [S.toDomSeq.Ω_empty hi] at h₁
        exact absurd h₁ (Set.notMem_empty _)
    · rw [hVdef]
      simp only [AverageHolo.moveC, Pi.smul_apply, smul_smul]
  rw [← hVdef]
  have hrow := relativeAverage_row_of_qGood1 hqg
  refine ⟨hqg, hrow.2, ?_⟩
  -- the moves of `V` of the size `s`, whose relative average is small
  have hsmall : ∀ᶠ H : Form1 N (SequenceAverages.N0 S) in 𝓝 0,
      ∀ μ x, vectorBlockSpacing S x * ‖H μ x‖ ≤ s := by
    refine eventually_all.2 fun μ ↦ eventually_all.2 fun x ↦ ?_
    have h₁ : Continuous fun H : Form1 N (SequenceAverages.N0 S) ↦
        vectorBlockSpacing S x * ‖H μ x‖ :=
      continuous_const.mul ((continuous_apply x).comp (continuous_apply μ)).norm
    refine (h₁.continuousAt.eventually (gt_mem_nhds ?_)).mono fun _ h₂ ↦ h₂.le
    change vectorBlockSpacing S x * ‖(0 : Mat)‖ < s
    rw [norm_zero, mul_zero]; exact hs
  have hlog : ∀ᶠ H : Form1 N (SequenceAverages.N0 S) in 𝓝 0,
      ‖(c.ac : ℂ) • relativeAverage S V H c‖ < Real.log 2 := by
    have h₁ : ContinuousAt (fun H : Form1 N (SequenceAverages.N0 S) ↦
        ‖(c.ac : ℂ) • relativeAverage S V H c‖) 0 :=
      (hrow.1.continuousAt.const_smul (c.ac : ℂ)).norm
    refine h₁.eventually (gt_mem_nhds ?_)
    change ‖(c.ac : ℂ) • relativeAverage S V 0 c‖ < Real.log 2
    rw [relativeAverage_zero, Pi.zero_apply, smul_zero, norm_zero]
    exact Real.log_pos one_lt_two
  -- the normalised averages of a small move of `V`, from the levels of the pair
  have hnormal (H : Form1 N (SequenceAverages.N0 S)) (hHs : ∀ μ x, vectorBlockSpacing S x * ‖H μ x‖ ≤ s)
      (j : ℕ) (hj : j ≤ S.k) (y : Site (nn (hS S) S.mT S.k j)) (μ : Fin 4)
      (hy : levelPoint S j y ∈ S.Ω j ∨ levelPoint S j (y + unit _ μ) ∈ S.Ω j) :
      (admissibleFactorData S .mean V (AverageHolo.moveC V (aC S • H)) j).1 μ y =
        AverageHolo.moveC (averaged S V j)
          (Bseq (hS S) S.mT S.k (fun _ ↦ True) (fun W : (Mat)ˣ ↦ LogM (W : Mat)) V (aC S • H) j) μ y := by
    rcases j with _ | d
    · rfl
    obtain ⟨a, haΩ⟩ : ∃ a : Bool,
        levelPoint S (d + 1) (if a then y + unit _ μ else y) ∈ S.Ω (d + 1) := by
      rcases hy with hy | hy
      · exact ⟨false, by simpa using hy⟩
      · exact ⟨true, by simpa using hy⟩
    have hregion := layer_bond_region S W hW hRM hj μ y haΩ
    obtain ⟨b, hb⟩ : ∃ b : Fin 4 → ℤ, b = fun σ ↦ ((y σ).val : ℤ) := ⟨_, rfl⟩
    have htop : baseOf (hS S) S.mT S.k b (d + 1) (d + 1) = y := by
      rw [hb]; funext σ; simp [LevelsBridge.baseOf]
    rw [← hb] at hregion
    have hLL : (((2 * hS S + 1 : ℕ) : ℝ)) = S.L := by rw [← L_eq S]
    have hLd : 0 < (S.L : ℝ) ^ d := pow_pos hLp d
    have hadd (x : Fin 4 → ℤ) (hx : BoxGeometry.Lat (AxialStraightLattice.Lz (hS S)) 0 x) (ρ : Fin 4) :
        AxialStraightLattice.img (hS S) (baseOf (hS S) S.mT S.k b (d + 1) 0) 0 (x + Pi.single ρ 1) =
          AxialStraightLattice.img (hS S) (baseOf (hS S) S.mT S.k b (d + 1) 0) 0 x + unit _ ρ := by
      have h₁ := RegularAverages.img_unit (baseOf (hS S) S.mT S.k b (d + 1) 0) hx ρ
      rw [pow_zero, one_smul] at h₁
      exact h₁.symm
    -- the size of a form on the region
    have hform (X : Form1 N (SequenceAverages.N0 S)) (hX : ∀ μ x, vectorBlockSpacing S x * ‖X μ x‖ ≤ s)
        (ρ : Fin 4) (x : Fin 4 → ℤ) (hx : RelativeAverage.RB (hS S) (d + 1) μ 0 x ρ) :
        ‖(aC S • X) ρ (AxialStraightLattice.img (hS S) (baseOf (hS S) S.mT S.k b (d + 1) 0) 0 x)‖ ≤
          (S.L : ℝ) * s * ((((2 * hS S + 1 : ℕ) : ℝ)) ^ (d + 1))⁻¹ := by
      have h₁ := hsp (hregion x hx.2.1).1 (hX ρ
        (AxialStraightLattice.img (hS S) (baseOf (hS S) S.mT S.k b (d + 1) 0) 0 x))
      rw [Pi.smul_apply, Pi.smul_apply, WilsonLoop.norm_aC_smul, hLL, ← div_eq_mul_inv,
        le_div_iff₀ (pow_pos hLp _), pow_succ]
      have h₂ : sp S.L S.k d = (S.L : ℝ) ^ d * SequenceAverages.a0 S := rfl
      rw [h₂] at h₁
      have h₃ := mul_le_mul_of_nonneg_left h₁ hLp.le
      linarith only [h₃]
    have hlevels := hlev S hSh U hU (d + 1) hj μ b ((S.L : ℝ) ^ 2 * α) ((S.L : ℝ) * s) ((S.L : ℝ) * s)
      (fun l hl ↦ hsize l (hl.trans_le hj)) (by positivity) (hαc.trans hc₂) (by positivity)
      (hsc.trans hc₂) (by positivity) (hsc.trans hc₂) (fun ρ ν x hx h₀ h₁ h₂ h₃ ↦ by
        have k₁ := hregion _ h₁
        have k₂ := hregion _ h₂
        have k₃ := hregion _ h₃
        have hx' : BoxGeometry.Lat (AxialStraightLattice.Lz (hS S)) 0 (x + Pi.single ρ 1) :=
          fun σ ↦ by rw [pow_zero]; exact one_dvd _
        rw [hadd x hx ρ] at k₁
        rw [hadd x hx ν] at k₂
        rw [hadd _ hx' ν, hadd x hx ρ] at k₃
        refine (hs_plaq_sub_one_le_of_baseFieldBounds hWZ hB (Nat.le_of_succ_le hj)
          ⟨hregion x h₀, k₁, k₂, k₃⟩).trans (le_of_eq ?_)
        have k₄ : sp S.L S.k d = (S.L : ℝ) ^ d * SequenceAverages.a0 S := rfl
        rw [k₄, hLL, inv_pow, ← pow_mul, div_pow, mul_pow, ← pow_mul,
          show 2 * (d + 1) = d * 2 + 2 by ring, pow_add]
        have hL₀ := hLp.ne'
        have ha₀ := ha.ne'
        field_simp)
      (aC S • A) (aC S • H) (hform A hAs) (hform H hHs)
    have h₁ := (hlevels.2.2.1 (d + 1) le_rfl μ 0 (RB_top S (d + 1) μ)).2.2.1
    have h₂ := Bseq_eq_BchainV_on_chart S V (aC S • H) (d + 1) hj μ b
      (fun l hl ↦ hsize l (hl.trans_le hj)) (averaged S V) (fun _ _ _ _ _ ↦ rfl)
      (d + 1) le_rfl μ 0 (RB_top S (d + 1) μ)
    rw [img_top S (d + 1), htop, ← hVdef] at h₁
    rw [img_top S (d + 1), htop] at h₂
    rw [h₁]
    simp only [AverageHolo.moveC, h₂]
  filter_upwards [hsmall, hlog] with H hHs hHl
  -- the transformation of the gauged move is an admissible representative
  have hP : AdmissiblePairAt G S U A H c₄ C₁ C₃ := (hpair S hSh U A H α hα
    (hαc.trans (hc₃.trans (by linarith only [hcS]))) hU
    (fun p hp ↦ determiningBlockPlaquetteChart_of_baseFieldBounds hW hRM hWZ hα hB hp)
    fun μ x ↦ ⟨(hAs μ x).trans hsS, (hHs μ x).trans hsS⟩).1
  have hw : gaugedTransform S V (aC S • H) = pairTransformation S U A H := funext fun x ↦ by
    rw [hVdef]
    exact hP.principal x
  have hdef : IsAdmissibleRepresentative S .mean V (AverageHolo.moveC V (aC S • H))
      (pairTransformation S U A H) := by rw [hVdef]; exact hP.defined
  have hnorm : (admissibleFactorData S .mean V (AverageHolo.moveC V (aC S • H)) c.scale).1 c.val.2.2
      (crd S c.scale c.val.2.1) =
      AverageHolo.moveC (averaged S V c.scale)
        (Bseq (hS S) S.mT S.k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) V (aC S • H) c.scale)
        c.val.2.2 (crd S c.scale c.val.2.1) :=
    hnormal H hHs c.scale c.property.1 (crd S c.scale c.val.2.1) c.val.2.2 hc
  have hid := layerConstraintIdentityAt_of_normalized S V H (pairTransformation S U A H) c hRM hsize'
    hdef.2.1 hdef.1 (fun y ↦ hdef.2.2 y) hnorm
  have h₂ := hid.2 hHl
  rw [h₂, gaugedConfig, hw]

end CoreLean.RetainedVariational
