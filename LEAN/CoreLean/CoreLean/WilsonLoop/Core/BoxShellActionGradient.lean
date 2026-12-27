module

public import CoreLean.WilsonLoop.Core.ActionGradientDecay
public import CoreLean.WilsonLoop.Core.BoxActionCriticalLabel
public import CoreLean.WilsonLoop.Core.BoxFactorCovariance
public import CoreLean.WilsonLoop.Core.BoxWeightDistance

/-!
# The first order of the action with the weight `ζ` at the background of the box

"The weight at `U^♮_0`" in step (5b) of the proof of `prop:wilson-terms` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`).  Let `X` be a small and old component, `U^♮_0` the
background of its box in a gauge which is `1` off `Λ_X`, and `K^♮` the part of the first order in a
field `B'` on `𝐁_0` of the background field at `U^♮_0`.  By Claim A the action `A_X` has no first
order in the direction `K^♮`, so that of `ζ = 1 - (1 - ζ_X) - ζ₁` is minus those of `1 - ζ_X` and
`ζ₁`.  The plaquettes of `1 - ζ_X` are at the weighted distance `6 M R_n` from `𝐁_0`, and the
plaquettes of `U^♮_0` in the old region, where `ζ₁` lives, are at most `10 b L^{-2N}` in the units
of the layers.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.boxBondEnds`: the ends of the bonds of `𝐁_0`.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.card_boxBondEnds_le`: their number, `≤ 2N(100LMR_{h+1})⁴`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.le_siteDist_of_boxActionWeight_ne_one`: their weighted
  distance from the plaquettes of `1 - ζ_X`.
* `CoreLean.WilsonLoop.CubeTestParams.BoxLandauProperty`
  `.plaqDev_le_of_boxOldActionWeight_ne_zero`: the plaquettes of the background in the old region.
* `CoreLean.WilsonLoop.MinimiserConstants.TwoMinimisersComparison.norm_fderiv_boxFieldRows_le`: the
  first order in `B'` of the action with a weight, at any base on `X`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_fderiv_boxShellAction_le`: the first
  order of `A(ζ, ·)` at `U^♮_0`.

## Implementation notes

* The decay is that of `lem:two-minimisers`(ii), with the rate `½ δ₂`, in the place of
  `thm:background-field`(iv); half of it goes into `lem:summation`, whose condition on the block
  size is a hypothesis.  So the exponent is `3/2 δ₂ M R_n`; the Core has an unspecified `c > 0`.
* The plaquettes with `ζ_X ≠ 1` or `ζ₁ ≠ 0` lie in layers whose number of cells is not bounded
  (the layers `j < n` near `∂X`, `j < h` in `W_h`), hence the sum over the determining set in the
  place of the count of `sum_boxShellActionWeight_mul_le`.

## References

* Core, `prop:wilson-terms` (step (5b), "The weight at `U^♮_0`"), `lem:two-minimisers`(ii),
  `lem:summation`, `prop:box-background`(iv), `def:box-fluctuation`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks GaugeGroup SequenceIndex RetainedVariational

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace Label.IsSmallOld

/-! ### The ends of the bonds of `𝐁_0` -/

section Ends

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)

/-- **The ends of the bonds of `𝐁_0`**, as sites of the fine lattice (the centres of the points of
`T^{(i)}`). -/
def boxBondEnds : Finset (Site C.size) :=
  open Classical in univ.filter fun x ↦ ∃ i, ∃ hi : i ≤ C.k, ∃ b ∈ hX.boxBonds hL i hi,
    ∃ y ∈ bondEnds b, (C.cells i hi).centre y = x

variable {hX hL} in
theorem mem_boxBondEnds {x : Site C.size} : x ∈ hX.boxBondEnds hL ↔
    ∃ i, ∃ hi : i ≤ C.k, ∃ b ∈ hX.boxBonds hL i hi, ∃ y ∈ bondEnds b,
      (C.cells i hi).centre y = x := by
  simp [boxBondEnds]

variable {hX hL} {x : Site C.size}

/-- The ends of the bonds of `𝐁_0` lie within the distance `a_n` of `Λ_X`. -/
theorem mem_siteNbhd_treatedBox_of_mem_boxBondEnds (hx : x ∈ hX.boxBondEnds hL) :
    x ∈ siteNbhd (ℓ.treatedBox P X) (C.L ^ n) := by
  obtain ⟨i, hi, b, hb, y, hy, rfl⟩ := mem_boxBondEnds.1 hx
  have hin := (hX.le_and_mem_bondsWithin_of_mem hL (R := 1) (.inr hb)).1
  exact siteNbhd_mono Subset.rfl (Nat.pow_le_pow_right C.L_pos hin)
    (Scales.centre_mem_siteNbhd_of_mem_bondsMeeting
      (Scales.bondsMeeting_mono sdiff_subset ((hX.mem_boxBonds hL).1 hb).2.1) hy)

/-- The ends of the bonds of `𝐁_0` lie outside of `W_h^{∼1}`. -/
theorem notMem_oldNbhd_of_mem_boxBondEnds (hx : x ∈ hX.boxBondEnds hL) :
    x ∉ ℓ.oldNbhd X (P.oldOrder n) 1 := by
  obtain ⟨i, hi, b, hb, y, hy, rfl⟩ := mem_boxBondEnds.1 hx
  obtain ⟨h₁, h₂⟩ := not_or.1 (mt Scales.mem_bondsMeeting.2 ((hX.mem_boxBonds hL).1 hb).2.2)
  rcases mem_bondEnds.1 hy with rfl | rfl
  exacts [h₁, h₂]

/-- **The plaquettes of `1 - ζ_X` are far from `𝐁_0`** (Core, `prop:wilson-terms`, step (5b), "The
weight at `U^♮_0`"): the weighted distance is at least `6 M R_n`, for a sequence without domains
above `n`. -/
theorem le_siteDist_of_boxActionWeight_ne_one {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R]
    {D : DomainSeq C.toScales e he R} (hD : D.Ω (n + 1) = ∅)
    (hx : x ∈ hX.boxBondEnds hL) {p : Site C.size × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2)
    (hζ : ℓ.boxActionWeight X p ≠ 1) {z : Site C.size} (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) :
    6 * (C.M * C.R n : ℝ) ≤ D.siteDist (SmallFieldBlocks.bc D.toDomSeq z) x := by
  refine le_trans ?_ (D.dinf_div_pow_le_siteDist hD _ _)
  have h₁ := hX.le_dinf_of_boxActionWeight_ne_one hp hζ hz
    (mem_siteNbhd_treatedBox_of_mem_boxBondEnds hx)
  have h₂ : dinf z (SmallFieldBlocks.bc D.toDomSeq z) < C.L ^ D.toDomSeq.sc z :=
    SmallFieldBlocks.dinf_bc_lt _ z
  have h₃ : C.L ^ D.toDomSeq.sc z ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos
    (DomainSeq.sc_le_of_notMem (by rw [hD]; exact notMem_empty z))
  have h₄ := dinf_triangle z (SmallFieldBlocks.bc D.toDomSeq z) x
  have h₅ : 1 * C.L ^ n ≤ C.M * C.R n * C.L ^ n := Nat.mul_le_mul_right _
    (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _))
  have h : 6 * (C.M * C.R n) * C.L ^ n ≤ dinf (SmallFieldBlocks.bc D.toDomSeq z) x := by
    rw [mul_assoc]
    omega
  rw [le_div_iff₀ (by have := C.L_pos; positivity)]
  exact_mod_cast h

end Ends

section Count

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L}
  (𝔫 : StageNumbers C G)

/-- The ends of the bonds of `𝐁_0` are points of the determining set `𝐁` of `{Ω^X_i}`. -/
theorem boxBondEnds_subset_detB : hX.boxBondEnds hL ⊆
    SmallFieldBlocks.detB (hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq := fun x hx ↦ by
  obtain ⟨i, hi, b, hb, y, hy, rfl⟩ := mem_boxBondEnds.1 hx
  refine DomainSeq.centre_mem_detB _ (DomainSeq.sc_le_of_notMem fun h ↦ ?_)
  obtain ⟨-, h₁, h₂⟩ := (DomainSeq.mem_layerBonds _).1 ((hX.mem_boxBonds hL).1 hb).1
  have h := (mem_inter.1 h).1
  rcases mem_bondEnds.1 hy with rfl | rfl
  exacts [h₁ h, h₂ h]

include 𝔫 in
/-- **The number of the ends of the bonds of `𝐁_0`** (Core, `prop:wilson-terms`, steps (0), (5b)) is
at most `2 N (100 L M R_{h+1})⁴`: their blocks lie in `X^{∼-1} \ W_h`. -/
theorem card_boxBondEnds_le : (#(hX.boxBondEnds hL) : ℝ) ≤
    2 * P.depth * (100 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 := by
  classical
  set D := hX.stageLocalSeq hL 𝔫 P.depth with hD
  rw [← D.scaledSiteCount_filter_bc_mem (boxBondEnds_subset_detB 𝔫)]
  refine hX.scaledSiteCount_sdiff_oldNbhd_le hL 𝔫 fun x hx ↦ ?_
  have hxE := (mem_filter.1 hx).2
  have hxy : dinf x (SmallFieldBlocks.bc D.toDomSeq x) < C.L ^ D.toDomSeq.sc x :=
    SmallFieldBlocks.dinf_bc_lt _ x
  set y := SmallFieldBlocks.bc D.toDomSeq x
  refine mem_sdiff.2 ⟨componentInterior_subset_wilsonInnerSites ?_, fun hxW ↦ ?_⟩
  · -- the distance of `Λ_X` from the complement of `X` is `10 M R_n a_n`
    rw [componentInterior, hX.isUnion_r.shrinkSites_one_eq_deep]
    refine CubeGrid.subset_deep_of_distGE (D := (C.r n ℓ.ord_le).side) (by omega)
      (C.r n ℓ.ord_le).side_pos (A := {x}) (fun z hz x' hx' ↦ ?_) (mem_singleton_self x)
    rw [mem_singleton.1 hx', CubeSystem.r_side]
    obtain ⟨v, hv, hyv⟩ := mem_siteNbhd.1 (mem_siteNbhd_treatedBox_of_mem_boxBondEnds hxE)
    have h₁ := hX.distGE_treatedBox_compl v hv z hz
    have h₂ : C.L ^ D.toDomSeq.sc x ≤ C.L ^ n :=
      Nat.pow_le_pow_right C.L_pos (hX.sc_le hL 𝔫 x)
    have h₃ := dinf_triangle v y z
    have h₄ := dinf_triangle y x z
    have h₅ : 1 * C.L ^ n ≤ C.M * C.R n * C.L ^ n := Nat.mul_le_mul_right _
      (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _))
    rw [dinf_comm z x]
    rw [dinf_comm y v] at hyv
    rw [dinf_comm y x] at h₄
    omega
  · -- the blocks of the sites of `W_h` have the scales up to `h`, and do not leave `W_h^{∼1}`
    have h₁ := distGE_oldNbhd (ℓ := ℓ) (X := X) hX.oldOrder_lt 0 1 x hxW y
      (mem_compl.2 (notMem_oldNbhd_of_mem_boxBondEnds hxE))
    have h₂ : D.toDomSeq.sc x ≤ P.oldOrder n := DomainSeq.sc_le_of_notMem fun h ↦
      disjoint_left.1 (hX.disjoint_oldNbhd_stageLocalSeq_depth_Ω hL 𝔫)
        (oldNbhd_mono (by norm_num) hxW) h
    have h₃ := Nat.pow_le_pow_right C.L_pos (h₂.trans (Nat.le_succ _))
    have h₄ : 1 * C.L ^ (P.oldOrder n + 1) ≤
        C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := Nat.mul_le_mul_right _
      (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _))
    simp only [Nat.succ_eq_add_one] at h₃
    omega

end Count

end Label.IsSmallOld

variable [CompactSpace G.carrier] [NeZero N] [ConnectedSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
  {Kd : BackgroundFieldNumbers} {eMc : ℕ} {Q : LocalisedBackgroundConstants}

/-- **The first order in `B'` of an action with a weight** (Core, `prop:wilson-terms`, step (5b)):
`TwoMinimisersComparison.norm_fderiv_plaquetteActionOn_le_card` for the sequence `{Ω^X_i}` on `X`
and a field `B'` on `𝐁_0` with values in `𝔤`, `‖B'‖ ≤ δ`.  If the plaquettes `p` with `w(p) ≠ 0`
have `|U₀(∂p) - 1| ≤ β (a₀/a_{j(p)})²` and the weighted distance at least `D₀` from the ends of the
bonds of `𝐁_0`, then

`|d/dt A_X(w, e^{ia₀tK}U₀)|_{t=0}| ≤
  240 L⁴ C_c c₁(½, ½ δ₂) · 2N(100 L M R_{h+1})⁴ · β δ e^{-¼ δ₂ D₀}`. -/
theorem MinimiserConstants.TwoMinimisersComparison.norm_fderiv_boxFieldRows_le
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd Q)
    (hsum : summationR1 L (1 / 2) (Q.δ₂ / 2) ≤ 27 * (L : ℝ) ^ eMc) {C : CubeSystem}
    (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G} (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc) {n : ℕ}
    {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) {V₀ : Data G C.toScales} {U₀ : GField G C.size}
    {ρ B₆ α α' : ℝ} (h : (hX.stageLocalSeq hL 𝔫 P.depth).IsComplexAxialMinimiserDefined
      𝔫.cubeTest.hG ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.a₀v V₀ U₀ ρ B₆ (V₀.toLayer _))
    (hρ : 0 < ρ) (hU₀ : SupportField.restrict ((C.pi n ℓ.ord_le).unionSites X) U₀ ∈
      regularFields (hX.stageLocalSeq hL 𝔫 P.depth) ((C.pi n ℓ.ord_le).unionSites X)
        𝔫.cubeTest.hG α) (hα : α < α') (hα' : K.IsOperationClass Kd eMc α')
    (hα'₁ : α' ≤ K.B₃ * K.a₁v) {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat} {δ : ℝ} (hδ : 0 ≤ δ)
    (hB' : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B' i b ∈ G.lie ∧ ‖B' i b‖ ≤ δ)
    {w : Site C.size × Fin 4 × Fin 4 → ℝ} (hw : ∀ p, |w p| ≤ 1) {β D₀ : ℝ} (hβ : 0 ≤ β)
    (hU₀β : ∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), w p ≠ 0 → (plaqDev U₀ p : ℝ) ≤
      β * (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 P.depth).plaqMinLayer p)) ^ 2)
    (hfar : ∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), w p ≠ 0 →
      ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2, ∀ y ∈ hX.boxBondEnds hL,
        D₀ ≤ (hX.stageLocalSeq hL 𝔫 P.depth).siteDist
          (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq z) y) :
    ‖fderiv ℂ (fun A ↦ plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) w
        (expMul ((C.spacing 0 : ℝ) : ℂ) A U₀.toConfig)) 0
        ((hX.stageLocalSeq hL 𝔫 P.depth).supportBackgroundDeriv 𝔫.cubeTest.hG
          ((C.pi n ℓ.ord_le).unionSites X) V₀ U₀ ρ B₆ (hX.boxFieldRows hL 𝔫 B'))‖ ≤
      240 * (L : ℝ) ^ 4 * Q.Cc * summationC1 L (1 / 2) (Q.δ₂ / 2) *
        (2 * P.depth * (100 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4) * β * δ *
          Real.exp (-(Q.δ₂ / 4 * D₀)) := by
  have hfits := h𝔫.fits h𝔫.eMc_eq.ge (by norm_num) (hX.stageLocalSeq hL 𝔫 P.depth)
  have hcard := Label.IsSmallOld.card_boxBondEnds_le (hX := hX) (hL := hL) 𝔫
  have hCc := Q.Cc_nonneg
  have hc₁ := summationC1_nonneg L (1 / 2) (Q.δ₂ / 2)
  rw [← hX.lieRows_boxLieField hL 𝔫 (hG := 𝔫.cubeTest.hG) fun i hi b hb ↦ (hB' i hi b hb).1]
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  rw [h𝔫.a₀v_eq] at h
  refine (hQ.norm_fderiv_plaquetteActionOn_le_card (Z := h𝔫.stageSupport hX hL P.depth) hfits
    h𝔫.eMc_eq.ge le_rfl h hρ hU₀ hα hα' hα'₁ hδ (S₂ := fun i ↦ {b | ∃ hi, b ∈ hX.boxBonds hL i hi})
    (fun i hi b _ hb ↦ hX.boxLieField_of_notMem hL (hi := hi) fun h ↦ hb ⟨hi, h⟩)
    (fun i hi b _ ⟨hi', hb⟩ ↦ hX.norm_val_boxLieField_le hL hδ hB' i b) ?_
    (Label.IsSmallOld.boxBondEnds_subset_detB (hL := hL) 𝔫)
    (fun i hi b _ ⟨hi', hb⟩ y hy ↦ Label.IsSmallOld.mem_boxBondEnds.2 ⟨i, hi, b, hb, y, hy, rfl⟩)
    (fun p _ ↦ hw p) hβ hU₀β hfar).trans ?_
  · rw [h𝔫.eMc_eq]
    exact_mod_cast hsum
  · gcongr

omit [ConnectedSpace G.carrier] in
/-- **The plaquettes of the background of the box in the old region** (Core, `prop:wilson-terms`,
steps (1), (5b)): a field with the Landau gauge of `prop:box-background`(iv) and the bound `b` has
`|F(∂p) - 1| ≤ 10 b L^{-2N} (a₀/a_{j(p)})²` for the plaquettes `p` with `ζ₁(p) ≠ 0`, `j(p)` the
layer of `p` in `{Ω^X_i}`, as `j(p) ≤ h = n - N`. -/
theorem CubeTestParams.BoxLandauProperty.plaqDev_le_of_boxOldActionWeight_ne_zero
    {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) {F : GField G C.size} {ρ₀ B₆ b : ℝ}
    (H : 𝔫.cubeTest.BoxLandauProperty n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X)
      (ℓ.reducedRegion P.toOperationParams X n) F ρ₀ B₆ b) (hb₀ : 0 ≤ b) (hb : b ≤ 1 / 512)
    {p : Site C.size × Fin 4 × Fin 4} (hp : ℓ.boxOldActionWeight P.toOperationParams X p ≠ 0) :
    (plaqDev F p : ℝ) ≤ 10 * b * (C.L : ℝ)⁻¹ ^ (2 * P.depth) *
      (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 P.depth).plaqMinLayer p)) ^ 2 := by
  have hpZ := Label.plaqCorners_subset_reducedRegion hp
  refine (H.plaqDev_le hX.reducedRegion_self_subset_treatedBox hb
    (hpZ.trans (hX.reducedRegion_mono (Nat.le_succ _) hX.oldOrder_lt))).trans ?_
  have hj : (hX.stageLocalSeq hL 𝔫 P.depth).plaqMinLayer p ≤ P.oldOrder n := by
    refine (DomainSeq.plaqMinLayer_le_sc _ (mem_plaqCorners_self ..)).trans
      (DomainSeq.sc_le_of_notMem fun h ↦ ?_)
    refine disjoint_left.1 (hX.disjoint_oldNbhd_stageLocalSeq_depth_Ω hL 𝔫) ?_ h
    rw [← hX.reducedRegion_oldOrder_add_one]
    exact hpZ (mem_plaqCorners_self ..)
  set j := (hX.stageLocalSeq hL 𝔫 P.depth).plaqMinLayer p
  have hn : P.oldOrder n + P.depth = n := by
    have := hX.isActive.one_le_oldOrder
    unfold OperationParams.oldOrder at this ⊢
    omega
  have hL₁ : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hL₀ : (0 : ℝ) < C.L := zero_lt_one.trans_le hL₁
  have hsp (i : ℕ) : C.spacing 0 / C.spacing i = ((C.L : ℝ) ^ i)⁻¹ := by
    rw [Scales.spacing_div_spacing]
    simp
  rw [mul_assoc (10 * b)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hkey : ((C.L : ℝ) ^ n)⁻¹ ≤ (C.L : ℝ)⁻¹ ^ P.depth * ((C.L : ℝ) ^ j)⁻¹ := by
    rw [inv_pow, ← mul_inv, ← pow_add]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hL₁ (by omega))
  rw [pow_mul', ← mul_pow, hsp, hsp]
  exact pow_le_pow_left₀ (by positivity) hkey 2

variable {c₉ B₈ c₁₀ C₁₄ : ℝ}

/-- **The first order of the action with the weight `ζ` at the background of the box** (Core,
`prop:wilson-terms`, step (5b), "The weight at `U^♮_0`").  Let `K`, `Kd`, `c₉`, `B₈`, `c₁₀` be as in
`exists_fderiv_action_boxFieldRows_eq_zero`, and let `lem:two-minimisers`(ii) hold with the numbers
`Q`, whose rate `δ₂` satisfies the condition `r₁(½, ½ δ₂) ≤ 27 M_c` of `lem:summation`.  There are
`0 < c₁₀' ≤ c₁₀` and `C₀ ≥ 0`, which depend on none of `M`, the lattice, the label and the fields,
with the following property.  Let `U^♮_0 = F^u` be the background of the box of `X` in a gauge which
is `1` off `Λ_X`, as there, and let `F` have the Landau gauge of `prop:box-background`(iv) with the
bound `b ≤ 1/512`; the Core has `b = C₁₄M⁷ε/5`.  Then for `B'` on `𝐁_0` with values in `𝔤` and
`‖B'‖ ≤ δ`, and the part `K^♮` of the first order in `B'` at the base `U^♮_0`,

`|d/dt A(ζ, e^{ia₀tK^♮}U^♮_0)|_{t=0}| ≤
  C₀ (M R_{h+1})⁴ N δ (M⁶ε e^{-(3/2) δ₂ M R_n} + b L^{-2N})`. -/
theorem HasSupportMovedMinimiser.exists_norm_fderiv_boxShellAction_le
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd Q)
    (hsum : summationR1 L (1 / 2) (Q.δ₂ / 2) ≤ 27 * (L : ℝ) ^ eMc) :
    ∃ c₁₀' C₀ : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 0 ≤ C₀ ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
      𝔫.MinimiserSetting K hr hG eMc →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X),
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      ∀ V : GField G (C.cellNum n),
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ (R : SignedPerm (Fin 4)) (F : GField G C.size),
      SupportField.restrict ((C.pi n ℓ.ord_le).unionSites X) F =
        ℓ.boxMinimiserAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V →
      ∀ ρ₀ B₆' b : ℝ, 0 ≤ b → b ≤ 1 / 512 →
      𝔫.cubeTest.BoxLandauProperty n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X)
        (ℓ.reducedRegion P.toOperationParams X n) F ρ₀ B₆' b →
      ∀ u : Site C.size → G.carrier, (∀ x ∉ ℓ.treatedBox P.toOperationParams X, u x = 1) →
      ∀ a : ℝ, 2 * ((C.L : ℝ) ^ 2 * (K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε)) ≤ a → Kd.Cd' * a ≤ K.a₁v →
      ∀ (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat) (δ : ℝ), 0 ≤ δ →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B' i b ∈ G.lie ∧ ‖B' i b‖ ≤ δ) →
      ‖fderiv ℂ (fun A ↦ plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.boxShellActionWeight P.toOperationParams X)
          (expMul ((C.spacing 0 : ℝ) : ℂ) A (F.gauge u).toConfig)) 0
          ((hX.stageLocalSeq hL 𝔫 P.depth).supportBackgroundDeriv 𝔫.cubeTest.hG
            ((C.pi n ℓ.ord_le).unionSites X) (Data.averages 𝔫.cubeTest.hr (F.gauge u))
            (F.gauge u) (Kd.Cd * a) Kd.B₆ (hX.boxFieldRows hL 𝔫 B'))‖ ≤
        C₀ * (C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth * δ *
          ((C.M : ℝ) ^ 6 * ε * Real.exp (-(3 / 2 * Q.δ₂ * (C.M * C.R n))) +
            b * (C.L : ℝ)⁻¹ ^ (2 * P.depth)) := by
  obtain ⟨c₁, hc₁, hle₁, hA⟩ := hS.exists_fderiv_action_boxFieldRows_eq_zero hMc hc hb
  have hB₃ := K.B₃_pos
  have hB₈ : 0 < B₈ := zero_lt_one.trans_le hc.one_le
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast K.L_pos
  have ha₁ := K.a₁v_pos
  have hreg := regAvgSmallConst_pos G hr.pos K.L_pos
  have hεs := K.εStar_pos (Kd := Kd) (eMc := eMc)
  have hcp := twoMinimisersThreshold_pos (N := N)
  -- the constant `α'` of the class of the configurations near the base
  obtain ⟨α', hα'₀, hα'c, hα'₁⟩ : ∃ α' > 0, K.IsOperationClass Kd eMc α' ∧ α' ≤ K.B₃ * K.a₁v := by
    refine ⟨min (min (twoMinimisersThreshold N) (K.B₃ * K.a₁v))
      (min (regAvgSmallConst G r L / L ^ 2) (K.εStar Kd eMc / (2 * L ^ 2))), by positivity,
      ⟨by positivity, (min_le_left _ _).trans (min_le_left _ _), ?_, ?_⟩,
      (min_le_left _ _).trans (min_le_right _ _)⟩
    · have := (min_le_right (min (twoMinimisersThreshold N) (K.B₃ * K.a₁v)) _).trans
        (min_le_left (regAvgSmallConst G r L / L ^ 2) (K.εStar Kd eMc / (2 * L ^ 2)))
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    · have := (min_le_right (min (twoMinimisersThreshold N) (K.B₃ * K.a₁v)) _).trans
        (min_le_right (regAvgSmallConst G r L / L ^ 2) (K.εStar Kd eMc / (2 * L ^ 2)))
      rw [le_div_iff₀ (by positivity)] at this
      linarith
  have hCc := Q.Cc_nonneg
  have hsC := summationC1_nonneg L (1 / 2) (Q.δ₂ / 2)
  set C₁ := 240 * (L : ℝ) ^ 4 * Q.Cc * summationC1 L (1 / 2) (Q.δ₂ / 2) * (2 * (100 * L) ^ 4)
    with hC₁
  have hC₁₀ : 0 ≤ C₁ := by positivity
  refine ⟨min c₁ (α' / (10 * (K.B₃ * B₈))), C₁ * (K.B₃ * B₈ + 10), by positivity,
    (min_le_left _ _).trans hle₁, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 n ℓ P X hX ε hε h16 h5 V hV R F hF ρ₀ B₆' b hb₀ hb512 hLan u hu a ha haK B' δ hδ
    hB'
  have hm₁ : min c₁ (α' / (10 * (K.B₃ * B₈))) ≤ c₁ := min_le_left _ _
  obtain ⟨hregu, hbase⟩ := hA C hL 𝔫 h𝔫 n ℓ P X hX ε hε (h16.trans (by linarith))
    (h5.trans (by linarith)) V hV R F hF u hu
  obtain ⟨hdefd, hzero⟩ := hbase a ha haK
  set D := hX.stageLocalSeq hL 𝔫 P.depth with hD
  set Z := (C.pi n ℓ.ord_le).unionSites X with hZ
  set α := K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε with hαdef
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have hα₀ : 0 ≤ α := by positivity
  have hα : α < α' := by
    have h₁ : (C.M : ℝ) ^ 6 * ε ≤ 5 * (α' / (10 * (K.B₃ * B₈))) :=
      ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) hε.le).trans h16).trans
        (by linarith [min_le_right c₁ (α' / (10 * (K.B₃ * B₈)))])
    have h₂ : 5 * (α' / (10 * (K.B₃ * B₈))) * (K.B₃ * B₈) = α' / 2 := by field_simp; norm_num
    have h₃ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ K.B₃ * B₈)
    rw [h₂] at h₃
    rw [hαdef]
    linarith
  have ha₀ : 0 < a := lt_of_lt_of_le (by have := C.L_pos; positivity) ha
  have hρ : 0 < Kd.Cd * a := mul_pos (by linarith [Kd.one_le_Cd]) ha₀
  -- the bound with a weight, for the two weights of `1 - ζ = (1 - ζ_X) + ζ₁`
  set T : (Site C.size × Fin 4 × Fin 4 → ℝ) → ℂ := fun w ↦
    fderiv ℂ (fun A ↦ plaquetteActionOn Z w
      (expMul ((C.spacing 0 : ℝ) : ℂ) A (F.gauge u).toConfig)) 0
      (D.supportBackgroundDeriv 𝔫.cubeTest.hG Z (Data.averages 𝔫.cubeTest.hr (F.gauge u))
        (F.gauge u) (Kd.Cd * a) Kd.B₆ (hX.boxFieldRows hL 𝔫 B')) with hT
  have hsplit : T (ℓ.boxShellActionWeight P.toOperationParams X) =
      T 1 - T (fun p ↦ 1 - ℓ.boxActionWeight X p) -
        T (ℓ.boxOldActionWeight P.toOperationParams X) := by
    simp only [hT, fderiv_plaquetteActionOn_expMul, ← sum_sub_distrib, ← sub_smul,
      ← Complex.ofReal_sub, Pi.one_apply]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [hX.boxActionWeight_eq_add]
    congr 2
    ring
  have hT₁ : T 1 = 0 := hzero B' fun i hi b hb ↦ (hB' i hi b hb).1
  have hbd : ∀ {w : Site C.size × Fin 4 × Fin 4 → ℝ}, (∀ p, |w p| ≤ 1) → ∀ {β D₀ : ℝ}, 0 ≤ β →
      (∀ p ∈ plaquettesIn Z, w p ≠ 0 → (plaqDev (F.gauge u) p : ℝ) ≤
        β * (C.spacing 0 / C.spacing (D.plaqMinLayer p)) ^ 2) →
      (∀ p ∈ plaquettesIn Z, w p ≠ 0 → ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2,
        ∀ y ∈ hX.boxBondEnds hL, D₀ ≤ D.siteDist (SmallFieldBlocks.bc D.toDomSeq z) y) →
      ‖T w‖ ≤ C₁ * (C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth * δ *
        (β * Real.exp (-(Q.δ₂ / 4 * D₀))) := fun hw β D₀ hβ h₁ h₂ ↦ by
    refine (hQ.norm_fderiv_boxFieldRows_le hsum hL h𝔫 hX hdefd hρ hregu hα hα'c hα'₁ hδ hB' hw hβ
      h₁ h₂).trans_eq ?_
    rw [hC₁, h𝔫.L_eq]
    ring
  have hΩ : D.Ω (n + 1) = ∅ := by
    refine subset_empty.1 ((hX.stageLocalSeq_depth_Ω_subset_reducedΩ hL 𝔫 _).trans ?_)
    rw [Label.reducedΩ_of_gt (Nat.lt_succ_self n)]
  -- the plaquettes of `1 - ζ_X`
  have h₁ : ‖T fun p ↦ 1 - ℓ.boxActionWeight X p‖ ≤
      C₁ * (C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth * δ *
        (α * Real.exp (-(Q.δ₂ / 4 * (6 * (C.M * C.R n))))) := by
    refine hbd (fun p ↦ ?_) hα₀ (fun p hp _ ↦ ?_) fun p hp hw z hz y hy ↦ ?_
    · obtain ⟨h₀, h₁⟩ := Label.boxActionWeight_mem_Icc (ℓ := ℓ) (X := X) p
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · have : (plaqDev ((SupportField.restrict Z (F.gauge u)).extend (F.gauge u)) p : ℝ) ≤ _ :=
        MinimiserConstants.plaqDev_extend_le_of_le_sc (Z := h𝔫.stageSupport hX hL P.depth)
          hα₀ hregu hp (fun z hz ↦ D.plaqMinLayer_le_sc hz) (F.gauge u)
      rwa [SupportField.extend_restrict] at this
    · exact Label.IsSmallOld.le_siteDist_of_boxActionWeight_ne_one
        hΩ hy (mem_plaquettesIn.1 hp).1.ne
        (fun h ↦ hw (sub_eq_zero.2 h.symm)) hz
  -- the plaquettes of `ζ₁`
  have h₂ : ‖T (ℓ.boxOldActionWeight P.toOperationParams X)‖ ≤
      C₁ * (C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth * δ *
        (10 * b * (C.L : ℝ)⁻¹ ^ (2 * P.depth) * Real.exp (-(Q.δ₂ / 4 * 0))) := by
    refine hbd (fun p ↦ ?_) (by positivity) (fun p hp hw ↦ ?_) fun p hp hw z hz y hy ↦
      D.siteDist_nonneg _ _
    · obtain ⟨h₀, h₁⟩ := Label.boxOldActionWeight_mem_Icc (ℓ := ℓ) (P := P.toOperationParams)
        (X := X) (p := p)
      exact abs_le.2 ⟨by linarith, h₁⟩
    · rw [plaqDev_gauge]
      exact CubeTestParams.BoxLandauProperty.plaqDev_le_of_boxOldActionWeight_ne_zero hX hL 𝔫 hLan
        hb₀ hb512 hw
  change ‖T (ℓ.boxShellActionWeight P.toOperationParams X)‖ ≤ _
  rw [hsplit, hT₁, zero_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  refine (add_le_add h₁ h₂).trans ?_
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one, ← mul_add,
    show Q.δ₂ / 4 * (6 * (C.M * C.R n : ℝ)) = 3 / 2 * Q.δ₂ * (C.M * C.R n) by ring]
  set E := Real.exp (-(3 / 2 * Q.δ₂ * (C.M * C.R n)))
  set q := (C.L : ℝ)⁻¹ ^ (2 * P.depth)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hq : 0 ≤ q := by positivity
  have hfin : α * E + 10 * b * q ≤ (K.B₃ * B₈ + 10) * ((C.M : ℝ) ^ 6 * ε * E + b * q) := by
    have h₁ : 0 ≤ K.B₃ * B₈ * (b * q) := by positivity
    have h₂ : 0 ≤ (C.M : ℝ) ^ 6 * ε * E := by positivity
    rw [hαdef]
    nlinarith
  refine (mul_le_mul_of_nonneg_left hfin (by positivity)).trans_eq (by ring)

end CoreLean.WilsonLoop
