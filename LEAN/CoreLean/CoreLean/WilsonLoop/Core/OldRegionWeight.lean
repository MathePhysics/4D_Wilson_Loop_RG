module

public import CoreLean.WilsonLoop.Core.OldRegionAction
public import CoreLean.WilsonLoop.Core.OldRegionStepA

/-!
# The action near the old region with the coupling function — `prop:wilson-local-complex`, Step A

The Wilson part of a small and old component carries the coupling `g''(x)⁻²`, which on the layers
`j ≤ h` of the old region is as large as `w_j` and differs from `g_n⁻²` by a bounded amount outside
`W_h` (`lem:treated-coupling`).  For a weight with such bounds we compare the actions on the
plaquettes in `W_h^{∼3}` of the configuration of the first stage at complex data, which agree with
the real ones on the bonds with an end in `W_h^{∼1}`, and at real data.  Outside `W_h` the change
is of the first order in the rows.  In `W_h` the rows are seen from the distance `L M R_{h+1}`,
and from a site of the layer `j` across the layers between `j` and `h`; so the factor
`λ_j = L^{-16 max{h-j-2, 0}}` pays for the number of the sites, and an exponentially small number
for the coupling.

## Main statements

* `Label.IsSmallOld.rowGrowthLE_stageLocalSeq_zero_of_mem_oldNbhd_zero`: the growth of the rows seen
  from `W_h`.
* `HasSupportMovedMinimiser.exists_isComplexComparisonMove_oldNbhd`: the move of the configuration,
  with the growth of its rows seen from the sites of `W_h^{∼3}`.
* `HasSupportMovedMinimiser.exists_norm_plaquetteActionOn_oldNbhd_weight_sub_le`: the change of the
  weighted action.

## References

* Core, `prop:wilson-local-complex` (Step A, "The weight `g''⁻²` differs from `g_n⁻²` by `e`"),
  `lem:weighted-action`, `lem:treated-coupling`, `lem:distance`(ii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks Lattices RetainedVariational SequenceIndex _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

/-- **The plaquettes of a field of `𝔘_W(α)` in the unit of the layer of the base point** (Core,
`eq:plaquette-regular`), with the factor `L²` for a corner in the layer below. -/
theorem DomainSeq.plaqDev_extend_le_of_mem_regularFields_sc {S : Scales} {e : ℕ} {he : e ≤ S.mT}
    {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {W : Finset (Site S.size)} (hG : G.LieInput) {α : ℝ}
    (hα : 0 ≤ α) {U : SupportField G W} (hU : U ∈ regularFields D W hG α) (B : GField G S.size)
    {p : Site S.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn W) :
    (plaqDev (U.extend B) p : ℝ) ≤
      (S.L : ℝ) ^ 2 * α * (S.spacing 0 / S.spacing (D.toDomSeq.sc p.1)) ^ 2 := by
  obtain ⟨hlt, hpW⟩ := mem_plaquettesIn.1 hp
  have hjk : D.plaqMinLayer p ≤ S.k :=
    (D.plaqMinLayer_le_sc (mem_plaqCorners_self ..)).trans (D.toDomSeq.sc_le p.1)
  refine (plaqDev_extend_le_of_mem_regularFields D hG hα hU B hjk
    (subset_inter hpW (D.plaqCorners_subset_Ω_plaqMinLayer p))).trans ?_
  rw [← S.spacing_zero_div_succ_sq_mul]
  have h₀ := S.spacing_pos 0
  have ha := S.spacing_pos (D.toDomSeq.sc p.1)
  calc _ = (S.L : ℝ) ^ 2 * α * (S.spacing 0 / S.spacing (D.plaqMinLayer p + 1)) ^ 2 := by ring
    _ ≤ _ := by
      have hj := S.spacing_pos (D.plaqMinLayer p + 1)
      gcongr
      exact S.spacing_monotone (D.sc_le_plaqMinLayer_add_one hlt.ne)

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-- **The layers of the stage `0` in `W_h` are those of the label.** -/
theorem sc_stageLocalSeq_zero_of_mem_oldLayer {j : ℕ} (hj : j ≤ P.oldOrder n) {x : Site C.size}
    (hx : x ∈ ℓ.oldLayer P X j) : (hX.stageLocalSeq hL 𝔫 0).toDomSeq.sc x = j := by
  obtain ⟨hx₀, hxj, hxj'⟩ := mem_oldLayer.1 hx
  have hh := hX.oldOrder_lt
  refine ((hX.stageLocalSeq hL 𝔫 0).sc_le_of_notMem fun h ↦
    hxj' (hX.stageLocalSeq_zero_Ω_subset hL 𝔫 _ h)).antisymm
      (((hX.stageLocalSeq hL 𝔫 0).toDomSeq.mem_iff x _).1
        ((hX.mem_stageLocalSeq_Ω hL 𝔫 (hj.trans hh.le)).2 ⟨by rwa [stageΩ_zero],
          minimalDomain_anti (by omega : j ≤ P.oldOrder n + 1)
            (hX.oldNbhd_subset_minimalDomain le_rfl hL 𝔫.M₁_le 𝔫.eMc_add_two_le le_rfl hh
              le_rfl (oldNbhd_mono (Nat.zero_le _) hx₀))⟩))

/-- **The rows of the first stage seen from `W_h`** (Core, `prop:wilson-local-complex`, Step A: "the
further factor at the sites of `W_h`"): rows of growth `δ` seen from the centre of the block of a
site `x ∈ W_h` with the number `β`, which vanish at the bonds with an end in `W_h^{∼1}`, have the
growth `3δ` with the number `β e^{-δ(L M R_{h+1} - 2)} λ_j`, `j` the layer of `x`, for
`16 log L ≤ δ RM_c`. -/
theorem rowGrowthLE_stageLocalSeq_zero_of_mem_oldNbhd_zero {δ : ℝ} (hδ : 0 ≤ δ)
    (hlog : 16 * Real.log C.L ≤ δ * ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ))
    {b : LBond (hX.stageLocalSeq hL 𝔫 0).toSeqDom → Matrix (Fin N) (Fin N) ℂ} {β : ℝ} (hβ : 0 ≤ β)
    (hb₀ : ∀ c, (c.1.2.2, (hX.stageLocalSeq hL 𝔫 0).lbondSite c) ∈
      C.bondsMeeting c.scale c.2.1 (ℓ.oldNbhd X (P.oldOrder n) 1) → b c = 0)
    {x : Site C.size} (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 0)
    (hb : (hX.stageLocalSeq hL 𝔫 0).RowGrowthLE b δ β
      (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 0).toDomSeq x)) :
    (hX.stageLocalSeq hL 𝔫 0).RowGrowthLE b (3 * δ)
      (β * (Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1) - 2))) *
        oldLayerDecay C.L (P.oldOrder n) ((hX.stageLocalSeq hL 𝔫 0).toDomSeq.sc x)))
      (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 0).toDomSeq x) := by
  have hc (c) (hbc : b c ≠ 0) : (hX.stageLocalSeq hL 𝔫 0).lbondCentre c ∉
      ℓ.oldNbhd X (P.oldOrder n) 1 := fun h ↦ hbc (hb₀ c (Scales.mem_bondsMeeting.2 (.inl h)))
  have h₁ := hb.of_le_siteDist hβ hδ (ρ := C.L * C.M * C.R (P.oldOrder n + 1) - 2) fun c hbc ↦ by
    have h := hX.mul_le_siteDist_of_notMem_oldNbhd hL 𝔫 (k := 0) (r := 1) (by norm_num) hx
      (hc c hbc)
    have h' := (hX.stageLocalSeq hL 𝔫 0).siteDist_triangle x
      (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 0).toDomSeq x)
      ((hX.stageLocalSeq hL 𝔫 0).lbondCentre c)
    have h'' := (hX.stageLocalSeq hL 𝔫 0).siteDist_bc_le x
    push_cast at h
    linarith
  have h₂ := h₁.of_le_siteDist (by positivity) hδ
    (ρ := ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) *
      ((P.oldOrder n - (hX.stageLocalSeq hL 𝔫 0).toDomSeq.sc x - 1 : ℕ) : ℝ)) fun c hbc ↦ by
    obtain h | h := le_or_gt (P.oldOrder n) ((hX.stageLocalSeq hL 𝔫 0).toDomSeq.sc x)
    · rw [show P.oldOrder n - (hX.stageLocalSeq hL 𝔫 0).toDomSeq.sc x - 1 = 0 by omega,
        Nat.cast_zero, mul_zero]
      exact (hX.stageLocalSeq hL 𝔫 0).siteDist_nonneg _ _
    · refine le_of_eq_of_le ?_ ((hX.pathsMeet_stageLocalSeq_zero_of_notMem_oldNbhd hL 𝔫 le_rfl
        hX.oldOrder_lt (by norm_num : 1 ≤ 8)
        (hX.bc_stageLocalSeq_zero_mem_oldNbhd hL 𝔫 (by norm_num) hx) (hc c hbc)).le_siteDist
          ((hX.stageLocalSeq hL 𝔫 0).bc_notMem_Ω_sc_succ x))
      rw [Nat.sub_sub, Nat.cast_sub h]
      push_cast
      ring
  refine fun c ↦ (h₂ c).trans ?_
  rw [show δ + δ + δ = 3 * δ by ring, mul_assoc β]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (Real.exp_nonneg _)) hβ) (Real.exp_nonneg _)
  rw [← mul_assoc]
  exact exp_neg_mul_le_oldLayerDecay C.L_pos hlog _ _

end Label.IsSmallOld

section Weight

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The decay of the move in `W_h`** (Core, `prop:wilson-local-complex`, Step A): the number
`e^{-κ(L M R_{h+1} - 2)} λ_j` at a site of the layer `j` of `W_h`, and `1` outside `W_h`. -/
def Label.IsSmallOld.oldDecay {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (κ : ℝ) (x : Site C.size) : ℝ :=
  open Classical in if x ∈ ℓ.oldNbhd X (P.oldOrder n) 0 then
    Real.exp (-(κ * (C.L * C.M * C.R (P.oldOrder n + 1) - 2))) *
      oldLayerDecay C.L (P.oldOrder n) ((hX.stageLocalSeq hL 𝔫 0).toDomSeq.sc x) else 1

omit [NeZero N] [CompactSpace G.carrier] in
theorem Label.IsSmallOld.oldDecay_nonneg {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (κ : ℝ) (x : Site C.size) :
    0 ≤ hX.oldDecay hL 𝔫 κ x := by
  unfold Label.IsSmallOld.oldDecay
  split_ifs
  exacts [mul_nonneg (Real.exp_nonneg _) (oldLayerDecay_nonneg _ _ _), zero_le_one]

omit [NeZero N] [CompactSpace G.carrier] in
theorem Label.IsSmallOld.oldDecay_le_one {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {κ : ℝ} (hκ : 0 ≤ κ) (x : Site C.size) :
    hX.oldDecay hL 𝔫 κ x ≤ 1 := by
  unfold Label.IsSmallOld.oldDecay
  split_ifs
  swap
  · exact le_rfl
  have h₁ : (28 : ℝ) ≤ C.L := by exact_mod_cast hL
  have h₂ : (1 : ℝ) ≤ C.M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne'
  have h₃ : (1 : ℝ) ≤ C.R (P.oldOrder n + 1) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne'
  have h₄ := one_le_mul_of_one_le_of_one_le h₂ h₃
  refine (mul_le_of_le_one_right (Real.exp_nonneg _)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))).trans ?_
  rw [Real.exp_le_one_iff, neg_nonpos]
  refine mul_nonneg hκ (sub_nonneg.2 ?_)
  rw [mul_assoc]
  nlinarith

/-- **The move near the old region at complex data** (Core, `prop:wilson-local-complex`, Step 1, the
field, and Step A): there are `δ > 0`, `C₂, C' ≥ 0`, `ϱ` and `c₀ > 0`, depending on the numbers `K`
and `Kd` only, with the following property.  Let the centre, the data `V'` and `W` and the numbers
`β` and `β₂` be as in `exists_norm_plaquetteActionOn_oldNbhd_sub_le`, and let `τ = β a_h + β₂`.
Then the configuration at `W` is on the bonds in `X` a move `(e^{ia₀H}U')^u` of the one at `V'`
(`IsComplexComparisonMove`), by rows which have, from every site `x` of `W_h^{∼3}`, the growth `δ/2`
with the number `L³ τ`, and in the layer `j` of `W_h` with the further factor
`e^{-(δ/6)(L M R_{h+1} - 2)} λ_j` (`oldDecay`).  By `HasComparisonBounds.size_le_of_rowGrowthLE` the
field `H` and its gradient are at most a constant times this number at `x` in the unit of its
layer. -/
theorem HasSupportMovedMinimiser.exists_isComplexComparisonMove_oldNbhd
    [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ δ C₂ C' ϱ c₀ : ℝ, 0 < δ ∧ 0 ≤ C₂ ∧ 0 ≤ C' ∧ 0 < c₀ ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P X} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {a t : ℝ}, 0 ≤ a → a ≤ c₀ →
      hX.IsRegularCentre hL 𝔫 Kd a Z →
      ∀ {V' : Data G C.toScales} {W : ComplexData N C.toScales} {β β₂ : ℝ},
      hX.IsFirstStageMove hL 𝔫 Z a t V' W β β₂ →
      ∃ b H u, IsComplexComparisonMove (hX.stageLocalSeq hL 𝔫 0) ((C.pi n ℓ.ord_le).unionSites X)
          ((hX.localMinimiser hL 𝔫 0 V').extend 1) δ C₂ C' b
          (hX.complexLocalMinimiser hL 𝔫 0 (hX.stageCentre hL 𝔫 Z 0) W) H u ∧
        ∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 3, (hX.stageLocalSeq hL 𝔫 0).RowGrowthLE b (δ / 2)
          ((C.L : ℝ) ^ 3 * (β * C.spacing (P.oldOrder n) + β₂) * hX.oldDecay hL 𝔫 (δ / 6) x)
          (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 0).toDomSeq x) := by
  classical
  obtain ⟨δ, C₂, C', ϱ, c₁, hδ, hC₂, hC', hc₁, H₁⟩ := hK.exists_isComplexComparisonMove Kd
  have ha₁v := K.a₁v_pos
  have hCd' : 0 < Kd.Cd' := by linarith [Kd.one_add_four_mul_Cd_le, Kd.one_le_Cd]
  refine ⟨δ, C₂, C', max ϱ (Real.log L * (16 * (6 / δ))), min (min c₁ (K.a₁v / Kd.Cd')) 1, hδ, hC₂,
    hC', by positivity, ?_⟩
  intro eMc hMc hϱ C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX Z a t ha hac hZ V' W β β₂ h
  have hβ := h.nonneg_left
  have hβ₂ := h.nonneg_right
  have ht := h.nonneg_deviation
  have hts := h.small
  simp only [le_min_iff] at hac
  simp only [max_le_iff] at hϱ
  obtain ⟨hϱ₁, hϱ₂⟩ := hϱ
  have hac₂ := (le_div_iff₀' hCd').1 hac.1.2
  have hh := hX.oldOrder_lt
  have hL₁ : (1 : ℝ) ≤ L := by
    rw [← h𝔫.L_eq]
    exact_mod_cast C.L_pos
  have hcen := hS.isRegularCentre_stageCentre hMc h𝔫 h𝔱 ha hac₂ hZ (m := 0) hh.le
  have hreg := hZ.isRegularData 0 hh.le
  have hU' := h𝔫.localMinimiser_eq_axialMinimiser h𝔱 hX hL 0 V'
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hcen hU'
  have hsn := C.spacing_pos n
  have hsh := C.spacing_pos (P.oldOrder n)
  -- the rows and the move
  obtain ⟨b, hbmem, hdata, hb₀, hbΛ⟩ := h.exists_rows (by linarith [hac.2])
  have hbs (c) : ‖b c‖ ≤ β * C.spacing n + β₂ := (norm_le_pi_norm b c).trans hbmem.2
  have hRM : (C.L : ℝ) ^ eMc ≤ ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by
    rw [h𝔫.eMc_eq]
    push_cast
    linarith [show (0 : ℝ) ≤ (C.L : ℝ) ^ eMc by positivity]
  obtain ⟨F, u, hF⟩ := H₁ (h𝔫.fits h𝔫.eMc_eq.ge (by norm_num) _) (hϱ₁.trans hRM)
    (h𝔫.stageSupport hX hL 0) hac.1.1 le_rfl ht (by positivity) hts hcen hreg hZ.radius_eq
    hZ.bound_eq h.isRegularData h.deviation_le b hbmem
  rw [hdata] at hF
  refine ⟨b, F, u, hU' ▸ hF, fun x hx ↦ ?_⟩
  -- the growth of the rows
  have hlog₁ : 16 * Real.log C.L ≤ δ / 6 * ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by
    rw [← mul_assoc, ← mul_div_assoc, div_le_iff₀ hδ] at hϱ₂
    linarith [mul_le_mul_of_nonneg_left hRM hδ.le]
  have hlog₀ : 0 ≤ Real.log C.L := Real.log_nonneg hL₁
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (C.L : ℝ) ^ 3 := ⟨_, rfl⟩
  have hq₁ : 1 ≤ q := hq ▸ one_le_pow₀ hL₁
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = β * C.spacing (P.oldOrder n) + β₂ := ⟨_, rfl⟩
  have hτ₀ : 0 ≤ τ := by rw [hτ]; positivity
  rw [← hτ, ← hq]
  have hgrow {ε : ℝ} (hε : δ / 6 ≤ ε) : (hX.stageLocalSeq hL 𝔫 0).RowGrowthLE b ε (q * τ)
      (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 0).toDomSeq x) := by
    have hRM₀ : (0 : ℝ) ≤ ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := Nat.cast_nonneg _
    have h := hX.rowGrowthLE_stageLocalSeq_zero hL 𝔫 (hε.trans' (by positivity))
      (by linarith [mul_le_mul_of_nonneg_right hε hRM₀]) hβ hβ₂ hb₀ hbΛ hbs hx
    refine fun c ↦ (h c).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    have h₁ := mul_le_mul_of_nonneg_left (C.spacing_monotone (hX.sc_stageLocalSeq_zero_le hL 𝔫
      (Label.oldNbhd_mono (by norm_num) hx))) hβ
    have h₂ := mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ q)
    have := le_mul_of_one_le_left hβ₂ hq₁
    rw [← hq, hτ]
    linarith
  unfold Label.IsSmallOld.oldDecay
  split_ifs with hx₀
  · have h := hX.rowGrowthLE_stageLocalSeq_zero_of_mem_oldNbhd_zero hL 𝔫 (by positivity) hlog₁
      (by positivity) hb₀ hx₀ (hgrow le_rfl)
    rwa [show 3 * (δ / 6) = δ / 2 by ring] at h
  · rw [mul_one]
    exact hgrow (by linarith)

/-- **The weighted action near the old region at complex data** (Core, `prop:wilson-local-complex`,
Step A, the term with the weight `e`): there are `δ > 0`, `C₁ ≥ 0`, `ϱ` and `c₀ > 0`, depending on
the numbers `K` and `Kd` only, with the following property.  Let the centre, the data `V'` and `W`
and the numbers `β` and `β₂` be as in `exists_norm_plaquetteActionOn_oldNbhd_sub_le`, and let
`τ = β a_h + β₂`.  Let `ζ` be a weight on the plaquettes in `W_h^{∼3}`, at most `w₁` at those based
outside `W_h` and at most `w_j` at those based in the layer `j ≤ h` of `W_h`.  Then

`|A(ζ, U^{ax}_X(W)) - A(ζ, U')| ≤
  C₁ τ (w₁ (L M R_{h+1})⁴ + e^{-δ L M R_{h+1}} ∑_{j ≤ h} N_j λ_j w_j)`,

with the numbers `N_j` and `λ_j` of `lem:treated-coupling`(ii). -/
theorem HasSupportMovedMinimiser.exists_norm_plaquetteActionOn_oldNbhd_weight_sub_le
    [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ δ C₁ ϱ c₀ : ℝ, 0 < δ ∧ 0 ≤ C₁ ∧ 0 < c₀ ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P X} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {a t : ℝ}, 0 ≤ a → a ≤ c₀ →
      hX.IsRegularCentre hL 𝔫 Kd a Z →
      ∀ {V' : Data G C.toScales} {W : ComplexData N C.toScales} {β β₂ : ℝ},
      hX.IsFirstStageMove hL 𝔫 Z a t V' W β β₂ →
      β * C.spacing (P.oldOrder n) + β₂ ≤ c₀ →
      ∀ {ζ : Site C.size × Fin 4 × Fin 4 → ℝ} {w₁ : ℝ} {w : ℕ → ℝ}, 0 ≤ w₁ → (∀ j, 0 ≤ w j) →
      (∀ p ∈ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3), p.1 ∉ ℓ.oldNbhd X (P.oldOrder n) 0 →
        |ζ p| ≤ w₁) →
      (∀ j ≤ P.oldOrder n, ∀ p ∈ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3),
        p.1 ∈ ℓ.oldLayer P X j → |ζ p| ≤ w j) →
      ‖plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3) ζ
            (hX.complexLocalMinimiser hL 𝔫 0 (hX.stageCentre hL 𝔫 Z 0) W) -
          plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3) ζ
            ((hX.localMinimiser hL 𝔫 0 V').extend 1).toConfig‖ ≤
        C₁ * (β * C.spacing (P.oldOrder n) + β₂) *
          (w₁ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 +
            Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) *
              ∑ j : Fin (P.oldOrder n + 1), (#(ℓ.oldLayerPoints P X j) : ℝ) *
                oldLayerDecay C.L (P.oldOrder n) j * w j) := by
  classical
  obtain ⟨δ, C₀, C', ϱ, c₁, hδ, hC₀, -, hc₁, H₁⟩ := hS.exists_isComplexComparisonMove_oldNbhd hK
  obtain ⟨C₂, hC₂e⟩ : ∃ C₂, C₂ = 8 * C₀ * summationC1 L (1 / 2) (δ / 2) := ⟨_, rfl⟩
  have hC₂ : 0 ≤ C₂ := hC₂e ▸ mul_nonneg (by positivity) (summationC1_nonneg _ _ _)
  have ha₁v := K.a₁v_pos
  have hB₃ := K.B₃_pos
  refine ⟨δ / 6, 252 * C₂ * L ^ 3 * (100 ^ 4 + Real.exp (δ / 6 * 2)),
    max ϱ (summationR1 L (1 / 2) (δ / 2)),
    min (min c₁ K.a₁v) (min (1 / (4097 * (C₂ + 1) * (L ^ 3 + 1)))
      (1 / (512 * (Real.sqrt N + 1) * (L ^ 2 + 1) * K.B₃))), by positivity, by positivity,
    by positivity, ?_⟩
  intro eMc hMc hϱ C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX Z a t ha hac hZ V' W β β₂ h hτc ζ w₁ w hw₁ hw hζ₁
    hζ₂
  obtain ⟨hϱ, hr1⟩ := max_le_iff.1 hϱ
  have hβ := h.nonneg_left
  have hβ₂ := h.nonneg_right
  simp only [le_min_iff] at hac hτc
  have hh := hX.oldOrder_lt
  have hL₁ : (1 : ℝ) ≤ L := by
    rw [← h𝔫.L_eq]
    exact_mod_cast C.L_pos
  have H := h𝔫.minimiserHyp_stageLocalSeq hX hL 0
  have hU' := h𝔫.localMinimiser_eq_axialMinimiser h𝔱 hX hL 0 V'
  have hUreg := H.axialMinimiser_mem_regularFields
    (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) ha
    (hac.1.2.trans h𝔫.a₁v_eq.ge) h.isRegularData
  rw [← hU'] at hUreg
  obtain ⟨b, F, u, hF, hrow⟩ := H₁ hMc hϱ h𝔫 h𝔱 ha hac.1.1 hZ h
  obtain rfl := h𝔫.L_eq
  have hRM : (C.L : ℝ) ^ eMc ≤ ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by
    rw [h𝔫.eMc_eq]
    push_cast
    linarith [show (0 : ℝ) ≤ (C.L : ℝ) ^ eMc by positivity]
  have hsn := C.spacing_pos n
  have hsh := C.spacing_pos (P.oldOrder n)
  -- the numbers
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (C.L : ℝ) ^ 3 := ⟨_, rfl⟩
  have hq₁ : 1 ≤ q := hq ▸ one_le_pow₀ hL₁
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = β * C.spacing (P.oldOrder n) + β₂ := ⟨_, rfl⟩
  have hτ₀ : 0 ≤ τ := by rw [hτ]; positivity
  rw [← hτ] at hτc ⊢
  rw [← hτ, ← hq] at hrow
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(δ / 6 * (C.L * C.M * C.R (P.oldOrder n + 1) - 2))) :=
    ⟨_, rfl⟩
  have hE₀ : 0 ≤ E := hE ▸ Real.exp_nonneg _
  have hα : 0 ≤ (C.L : ℝ) ^ 2 * (K.B₃ * a) := by positivity
  have hαs : Real.sqrt N * ((C.L : ℝ) ^ 2 * (K.B₃ * a)) ≤ 1 / 512 := by
    have h := (le_div_iff₀ (by positivity)).1 hac.2.2
    have : 0 ≤ K.B₃ * a := by positivity
    have : 0 ≤ Real.sqrt N * (K.B₃ * a) := by positivity
    have : 0 ≤ (C.L : ℝ) ^ 2 * (K.B₃ * a) := by positivity
    linarith
  have hqτ : C₂ * (q * τ) < 1 / 4096 := by
    have h := (le_div_iff₀ (by positivity)).1 hτc.2.1
    rw [← hq] at h
    have : 0 ≤ C₂ * τ := by positivity
    have : 0 ≤ q * τ := by positivity
    linarith
  have hsub {x} (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3) : x ∈ ℓ.oldNbhd X (P.oldOrder n) 8 :=
    Label.oldNbhd_mono (by norm_num) hx
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = hX.oldDecay hL 𝔫 (δ / 6) := ⟨_, rfl⟩
  have hκ₀ (x) : 0 ≤ κ x := hκ ▸ hX.oldDecay_nonneg hL 𝔫 _ x
  have hκ₁ (x) : κ x ≤ 1 := hκ ▸ hX.oldDecay_le_one hL 𝔫 (by positivity) x
  have hκin {x} (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 0) : κ x =
      E * oldLayerDecay C.L (P.oldOrder n) ((hX.stageLocalSeq hL 𝔫 0).toDomSeq.sc x) := by
    rw [hκ, hE, Label.IsSmallOld.oldDecay, ite_eq_left hx]
  have hκout {x} (hx : x ∉ ℓ.oldNbhd X (P.oldOrder n) 0) : κ x = 1 := by
    rw [hκ, Label.IsSmallOld.oldDecay, ite_eq_right hx]
  rw [← hκ] at hrow
  have hY₃ : ℓ.oldNbhd X (P.oldOrder n) 3 ⊆ (C.pi n ℓ.ord_le).unionSites X :=
    hX.oldNbhd_subset_unionSites le_rfl hh (by norm_num)
  let v (x : Site C.size) : ℝ := if x ∈ ℓ.oldNbhd X (P.oldOrder n) 0 then
    w ((hX.stageLocalSeq hL 𝔫 0).toDomSeq.sc x) else w₁
  have hv₀ (x) : 0 ≤ v x := by
    dsimp only [v]
    split_ifs
    exacts [hw _, hw₁]
  have key := hF.norm_plaquetteActionOn_sub_le hY₃ (ζ := ζ) (w₀ := v) hv₀ (fun p hp ↦ by
      dsimp only [v]
      split_ifs with hp₀
      · obtain ⟨j, -, hj⟩ := mem_biUnion.1 (hX.biUnion_oldLayer.symm.subset hp₀)
        have hjh := Nat.lt_succ_iff.1 j.2
        rw [hX.sc_stageLocalSeq_zero_of_mem_oldLayer hL 𝔫 hjh hj]
        exact hζ₂ _ hjh p hp hj
      · exact hζ₁ p hp hp₀)
    (Q := ℓ.oldNbhd X (P.oldOrder n) 3)
    (fun p hp _ ↦ (mem_plaquettesIn.1 hp).2 (mem_plaqCorners_self ..))
    (α := fun _ ↦ (C.L : ℝ) ^ 2 * (K.B₃ * a)) (ρ := fun x ↦ C₂ * (q * τ * κ x))
    (fun _ _ ↦ hα) (fun _ _ ↦ hαs) (fun p hp _ ↦ by
      have h := DomainSeq.plaqDev_extend_le_of_mem_regularFields_sc _ _ (by positivity) hUreg 1
        (plaquettesIn_mono hY₃ hp)
      exact h)
    (fun x hx ↦ hC₂e ▸ hF.size_le_of_rowGrowthLE hδ hC₀ (by have := H.two_mul_L_le; omega)
      (hr1.trans hRM) (mul_nonneg (by positivity) (hκ₀ x)) (hrow x hx))
    (fun x _ ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (by positivity) (hκ₁ x)) hC₂) hqτ)
  refine key.trans ?_
  -- the sums over the sites
  obtain ⟨f, hf⟩ : ∃ f : Site C.size → ℝ, f = fun x ↦
      (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 0).toDomSeq.sc x)) ^ 4 := ⟨_, rfl⟩
  have hf₀ (x) : 0 ≤ f x := by rw [hf]; positivity
  have hterm : ∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 3, v x * (C₂ * (q * τ * κ x) *
      (Real.sqrt N * ((C.L : ℝ) ^ 2 * (K.B₃ * a)) + 80 * (C₂ * (q * τ * κ x))) *
        (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 0).toDomSeq.sc x)) ^ 4) ≤
      C₂ * q * τ * (v x * κ x * f x) := fun x _ ↦ by
    have h₁ : C₂ * (q * τ * κ x) ≤ C₂ * (q * τ) := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (by positivity) (hκ₁ x)) hC₂
    have h₂ : 0 ≤ C₂ * (q * τ * κ x) := mul_nonneg hC₂ (mul_nonneg (by positivity) (hκ₀ x))
    have h₃ := mul_le_of_le_one_right h₂ (by linarith :
      Real.sqrt N * ((C.L : ℝ) ^ 2 * (K.B₃ * a)) + 80 * (C₂ * (q * τ * κ x)) ≤ 1)
    have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₃ (hf₀ x)) (hv₀ x)
    rw [hf] at h₄ ⊢
    linarith
  have hout : ∑ x ∈ ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 0,
      v x * κ x * f x ≤ w₁ * (100 ^ 4 * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) := by
    rw [sum_congr rfl fun x hx ↦ show v x * κ x * f x =
        w₁ * (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 4 by
      obtain ⟨hx₃, hx₀⟩ := mem_sdiff.1 hx
      simp only [v, hκout hx₀, hf, ite_eq_right hx₀,
        hX.sc_stageLocalSeq_zero_eq hL 𝔫 (hsub hx₃) hx₀, mul_one],
      sum_const, nsmul_eq_mul, mul_left_comm, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hX.card_oldNbhd_mul_le (k := 3) (by norm_num)))
      hw₁
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card sdiff_subset)) (by positivity)
  have hin : ∑ x ∈ ℓ.oldNbhd X (P.oldOrder n) 0, v x * κ x * f x ≤
      E * ∑ j : Fin (P.oldOrder n + 1), (#(ℓ.oldLayerPoints P X j) : ℝ) *
        oldLayerDecay C.L (P.oldOrder n) j * w j := by
    rw [← hX.biUnion_oldLayer, sum_biUnion (by
      simpa using Label.pairwiseDisjoint_oldLayer (ℓ := ℓ) (P := P) (X := X) Set.univ), mul_sum]
    refine sum_le_sum fun j _ ↦ ?_
    rw [sum_congr rfl fun x hx ↦ show v x * κ x * f x = w j *
        (E * oldLayerDecay C.L (P.oldOrder n) j) * (C.spacing 0 / C.spacing j) ^ 4 by
      simp only [v, hκin (Label.mem_oldLayer.1 hx).1, hf, ite_eq_left (Label.mem_oldLayer.1 hx).1,
        hX.sc_stageLocalSeq_zero_of_mem_oldLayer hL 𝔫 (Nat.lt_succ_iff.1 j.2) hx],
      sum_const, nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_left (hX.card_oldLayer_mul_le j)
      (mul_nonneg (hw j) (mul_nonneg hE₀ (oldLayerDecay_nonneg C.L (P.oldOrder n) j)))
    linarith
  have hEe : E = Real.exp (δ / 6 * 2) *
      Real.exp (-(δ / 6 * (C.L * C.M * C.R (P.oldOrder n + 1)))) := by
    rw [hE, ← Real.exp_add]
    ring_nf
  have hsum := sum_sdiff (Label.oldNbhd_mono (ℓ := ℓ) (X := X) (j := P.oldOrder n)
    (Nat.zero_le 3)) (f := fun x ↦ v x * κ x * f x)
  obtain ⟨J, hJ⟩ : ∃ J, J = ∑ j : Fin (P.oldOrder n + 1), (#(ℓ.oldLayerPoints P X j) : ℝ) *
      oldLayerDecay C.L (P.oldOrder n) j * w j := ⟨_, rfl⟩
  have hJ₀ : 0 ≤ J := hJ ▸ sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (oldLayerDecay_nonneg _ _ _)) (hw _)
  rw [← hJ, hEe] at hin
  rw [← hJ, ← hq]
  obtain ⟨ω, hω⟩ : ∃ ω, ω = Real.exp (-(δ / 6 * (C.L * C.M * C.R (P.oldOrder n + 1)))) := ⟨_, rfl⟩
  have hω₀ : 0 ≤ ω := hω ▸ Real.exp_nonneg _
  rw [← hω] at hin ⊢
  obtain ⟨κ₄, hκ₄⟩ : ∃ κ₄, κ₄ = (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 := ⟨_, rfl⟩
  have hκ₄₀ : 0 ≤ κ₄ := by rw [hκ₄]; positivity
  rw [← hκ₄] at hout ⊢
  calc _ ≤ 252 * ∑ x ∈ ℓ.oldNbhd X (P.oldOrder n) 3, C₂ * q * τ * (v x * κ x * f x) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by norm_num)
    _ = 252 * C₂ * q * τ * ∑ x ∈ ℓ.oldNbhd X (P.oldOrder n) 3, v x * κ x * f x := by
        rw [← mul_sum]; ring
    _ ≤ 252 * C₂ * q * τ * ((100 ^ 4 + Real.exp (δ / 6 * 2)) * (w₁ * κ₄ + ω * J)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h₁ : 0 ≤ Real.exp (δ / 6 * 2) * (w₁ * κ₄) := by positivity
        have h₂ : 0 ≤ ω * J := by positivity
        linarith
    _ = _ := by ring

end Weight

end CoreLean.WilsonLoop
