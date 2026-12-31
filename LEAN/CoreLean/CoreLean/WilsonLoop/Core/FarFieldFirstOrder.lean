module

public import CoreLean.WilsonLoop.Core.BoxShellActionGradient
public import CoreLean.WilsonLoop.Core.FarPlaquetteFirstOrder

/-!
# The first order of the action far from the old region — `prop:wilson-local-complex`, (B1)(ii)

Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `prop:wilson-local-complex`, Step B,
(B1)(ii), at real data: two bases of the last stage, whose data agree away from the old region, have
nearly the same first order of the action in a field `β` on the bonds of `𝐁_0` at the distance of at
least `½σ` from `W_h^{∼2}`.  A plaquette which is not contained in `W_h^{∼2}` is far from the bonds
where the data differ, and a plaquette in `W_h^{∼2}` is far from the bonds with `β ≠ 0`.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.div_eight_le_siteDist_of_mem_boxBonds`: the weighted
  distance of the bonds with `β ≠ 0` from `W_h^{∼2}`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.sum_plaquettes_mul_exp_boxHoleDist_le`: the sum over the
  plaquettes far from the old region.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_actionFirstOrder_sub_le_of_far`: the
  comparison of the first orders.

## Implementation notes

The Core compares the least actions of `X` and of a neighbourhood of `Λ_X` which avoids `W_h`.  Here
the first orders are compared plaquette by plaquette, so that neither the number of the sites of
`W_h` nor that of the outer collar enters.

## References

* Core, `prop:wilson-local-complex` (Step B, (B1)(ii)), `prop:wilson-terms` (step (5b)),
  `prop:comparison`(ii), `lem:summation`, `lem:layer-gain`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Blocks _root_.CoreLean.GaugeGroup SequenceIndex RetainedVariational

variable {N : ℕ} {G : GaugeGroup N}

/-! ### The weighted distance -/

namespace Label.IsSmallOld

section Distance

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-- **The ends of a bond of the layers far from `W_h^{∼2}`** (Core, `prop:wilson-local-complex`,
Step B, (B1)(ii), "at the weighted distance of at least `½ L M R_{h+1}`"): let `c` be a bond of
`𝐁_0` whose first end has at least the distance `½σ` from a site `z` of `W_h^{∼2}`,
`σ = M R_{h+1} a_{h+1}`.  Then both ends of `c` have at least the weighted distance
`⅛ L M R_{h+1}` from the centre of the block of `z`, for the last sequence `{Ω^X_i}`.

For a layer of an index of at most `h + 1` the second end is nearer to `z` by at most `a_{h+1}`, and
for a higher layer both ends lie in `Ω_{h+1}`, which does not meet `W_h^{∼3}`.  The constant is `⅛`
and not `½`, as `a_{h+1}` and the block of `z` are subtracted. -/
theorem div_eight_le_siteDist_of_mem_boxBonds {z : Site C.size}
    (hz : z ∈ ℓ.oldNbhd X (P.oldOrder n) 2) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ hX.boxBonds hL i hi)
    (hfar : C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) ≤
      2 * dinf z ((C.cells i hi).centre b.2)) {y : Site (C.cellNum i)} (hy : y ∈ bondEnds b) :
    (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) / 8 ≤ (hX.stageLocalSeq hL 𝔫 P.depth).siteDist
      (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq z)
      ((C.cells i hi).centre y) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := ⟨_, rfl⟩
  have h28 := C.mul_pow_le_M_mul_R_mul_pow hL (P.oldOrder n + 1)
  have hpow := Nat.pow_le_pow_right C.L_pos (Nat.le_succ (P.oldOrder n))
  have hpos := pow_pos C.L_pos (P.oldOrder n)
  have hgap := distGE_oldNbhd (ℓ := ℓ) (X := X) hX.oldOrder_lt 2 1 z hz
  simp only [Nat.succ_eq_add_one] at hpow
  rw [← hσ] at h28 hfar hgap
  -- the distance of the end from `z`
  have hzy : 2 * σ ≤ 5 * dinf z ((C.cells i hi).centre y) := by
    obtain hle | hlt := le_or_gt i (P.oldOrder n + 1)
    · have h₁ : dinf ((C.cells i hi).centre y) ((C.cells i hi).centre b.2) ≤ C.L ^ i := by
        rcases mem_bondEnds.1 hy with rfl | rfl
        · rw [dinf_self]
          exact Nat.zero_le _
        · rw [dinf_comm]
          exact (C.cells i hi).dinf_centre_add_unit_le b.2 b.1
      have h₂ := Nat.pow_le_pow_right C.L_pos hle
      have h₃ := dinf_triangle z ((C.cells i hi).centre y) ((C.cells i hi).centre b.2)
      omega
    · -- the ends lie in `Ω''_{h+1}`
      have h₁ : (C.cells i hi).centre y ∈ (hX.stageSeq hL P.depth).Ω (P.oldOrder n + 1) :=
        (hX.stageSeq hL P.depth).Ω_anti (by omega)
          ((hX.stageSeq hL P.depth).bondCells_subset_Ω_pred
            (Nat.mul_le_mul (by norm_num) C.L_le_M) hi
            ((hX.mem_boxBonds hL).1 hb).1 (by
              rcases mem_bondEnds.1 hy with rfl | rfl
              exacts [C.centre_mem_bondCells_left hi b, C.centre_mem_bondCells_right hi b]))
      rw [stageSeq_Ω, stageΩ_depth hX.isActive.depth_lt.le] at h₁
      have h₂ := hgap _ (mem_compl.2 fun h ↦ (mem_reducedΩ_iff_of_mem_unionSites (Nat.lt_add_one _)
        (hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt (by norm_num) h)).1 h₁
          (by rwa [hX.reducedRegion_oldOrder_add_one]))
      omega
  have hbc : dinf z (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq z) <
      C.L ^ P.oldOrder n := (SmallFieldBlocks.dinf_bc_lt _ z).trans_le
    (Nat.pow_le_pow_right C.L_pos
      (hX.sc_stageLocalSeq_le hL 𝔫 le_rfl (oldNbhd_mono (by norm_num) hz)))
  have key := (hX.stageLocalSeq hL 𝔫 P.depth).div_pow_le_siteDist_of_ball (m := P.oldOrder n)
    (r := (σ + 7) / 8) (x := (C.cells i hi).centre y)
    (y := SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq z)
    (fun w hw ↦ hX.notMem_stageLocalSeq_Ω_of_mem_oldNbhd hL 𝔫 le_rfl (by_contra fun h ↦ by
      have h₁ := hgap w (mem_compl.2 h)
      have h₂ := dinf_triangle z (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq z) w
      omega))
    (by
      have := dinf_triangle z (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq z)
        ((C.cells i hi).centre y)
      rw [dinf_comm]
      omega)
  rw [DomainSeq.siteDist_comm]
  refine le_trans ?_ key
  have hL₀ : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have h₃ : (σ : ℝ) ≤ 8 * ((σ + 7) / 8 : ℕ) := by exact_mod_cast (by omega : σ ≤ 8 * ((σ + 7) / 8))
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  refine le_trans (le_of_eq ?_) (h₃.trans_eq (mul_comm _ _))
  rw [hσ]
  push_cast
  ring

end Distance

/-! ### The plaquettes far from the old region -/

variable [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

omit [CompactSpace G.carrier] [NeZero N] in
/-- The distance `d_x` is not negative. -/
theorem boxHoleDist_nonneg (x : Site C.size) : 0 ≤ hX.boxHoleDist hL 𝔫 x := by
  have hL₁ : (C.L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast C.L_pos)
  have := sub_nonneg.2 hL₁
  unfold boxHoleDist
  split_ifs <;> positivity

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The sum over the far plaquettes** (Core, `prop:wilson-local-complex`, the number `𝒩ˢ_X ω`):
for plaquettes of `X` based within the distance `1` of the complement of `W_h^{∼2}` the sum of
`(a₀/a_i)⁴e^{-δd}` is at most `C T⁴Ne^{-¼δT}`, `T = LMR_{h+1}`, with
`C = 6·100⁴(2 + L⁸)(1 + 24(8L/δ)⁴)`.

One half of the exponent, with `d ≥ ½T`, gives `e^{-¼δT}`.  The other half gives a sum which is
bounded by `sum_spacing_pow_mul_exp_boxHoleDist_le`; there the part of the outer collar,
`L⁸(100LMR_n)⁴e^{-⅛δMR_n}`, is at most a number which depends on `L` and `δ` only. -/
theorem sum_plaquettes_mul_exp_boxHoleDist_le {δ : ℝ} (hδ₀ : 0 < δ)
    (hδ : 16 * Real.log C.L ≤ δ * ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ))
    {Q : Finset (Site C.size × Fin 4 × Fin 4)}
    (hQ : Q ⊆ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X))
    (hQ' : ∀ p ∈ Q, p.1 ∈ siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 2)ᶜ 1) :
    ∑ p ∈ Q, (C.spacing 0 / C.spacing ((hX.boxHoleSeq hL 𝔫).toDomSeq.sc p.1)) ^ 4 *
        Real.exp (-(δ * hX.boxHoleDist hL 𝔫 p.1)) ≤
      6 * (100 ^ 4 * (2 + (C.L : ℝ) ^ 8)) * (1 + 24 * (8 * C.L / δ) ^ 4) *
        ((C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth *
          Real.exp (-(δ / 4 * (C.L * C.M * C.R (P.oldOrder n + 1))))) := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = C.L * C.M * C.R (P.oldOrder n + 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Site C.size → ℝ, g = fun x ↦
    (C.spacing 0 / C.spacing ((hX.boxHoleSeq hL 𝔫).toDomSeq.sc x)) ^ 4 *
      Real.exp (-(δ / 2 * hX.boxHoleDist hL 𝔫 x)) := ⟨_, rfl⟩
  have hs (x) : 0 ≤ (C.spacing 0 / C.spacing ((hX.boxHoleSeq hL 𝔫).toDomSeq.sc x)) ^ 4 :=
    pow_nonneg (div_nonneg (C.spacing_pos _).le (C.spacing_pos _).le) _
  have hg₀ (x) : 0 ≤ g x := by
    rw [hg]
    exact mul_nonneg (hs x) (Real.exp_pos _).le
  -- the two halves of the exponent
  have hterm p (_ : p ∈ Q) :
      (C.spacing 0 / C.spacing ((hX.boxHoleSeq hL 𝔫).toDomSeq.sc p.1)) ^ 4 *
        Real.exp (-(δ * hX.boxHoleDist hL 𝔫 p.1)) ≤ g p.1 * Real.exp (-(δ / 4 * T)) := by
    rw [hg, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hs _)
    have h := hX.half_mul_le_boxHoleDist hL 𝔫 p.1
    rw [← hT] at h
    nlinarith
  have hsix : ∑ p ∈ Q, g p.1 ≤ 6 * ∑ x ∈ Q.image Prod.fst, g x :=
    sum_le_six_mul_sum_image_fst (fun p hp ↦ (mem_plaquettesIn.1 (hQ hp)).1) hg₀
  have hsum := hX.sum_spacing_pow_mul_exp_boxHoleDist_le hL 𝔫 (δ := δ / 2) (by linarith)
    (T := Q.image Prod.fst) fun x hx ↦ by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
      exact mem_inter.2 ⟨(mem_plaquettesIn.1 (hQ hp)).2 (mem_plaqCorners_self ..), hQ' p hp⟩
  have hL₀ : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  -- the numbers `T⁴N ≥ 1`
  have hV : 1 ≤ T ^ 4 * P.depth := by
    have h₁ : (1 : ℝ) ≤ T := by
      rw [hT]
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (mul_ne_zero (mul_ne_zero C.L_pos.ne'
        (pow_pos C.L_pos _).ne') (pow_pos C.L_pos _).ne')
    have h₂ : (1 : ℝ) ≤ P.depth := by
      have h₃ := hX.oldOrder_lt
      have h₄ : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
      exact_mod_cast (by omega : 1 ≤ P.depth)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h₁) h₂
  -- the outer collar
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 24 * (8 * C.L / δ) ^ 4 := ⟨_, rfl⟩
  have hA₀ : 0 ≤ A := by rw [hA]; positivity
  have hcoll : (C.L * C.M * C.R n : ℝ) ^ 4 * Real.exp (-(δ / 2 * (C.M * C.R n / 4))) ≤ A := by
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = δ / 8 * (C.M * C.R n) := ⟨_, rfl⟩
    have hy₀ : 0 ≤ y := by rw [hy]; positivity
    have h := Real.pow_div_factorial_le_exp y hy₀ 4
    have h₁ : (C.L * C.M * C.R n : ℝ) = 8 * C.L / δ * y := by
      rw [hy]
      field_simp
    have h₂ : δ / 2 * (C.M * C.R n / 4) = y := by rw [hy]; ring
    rw [h₁, h₂, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), mul_pow, hA]
    have h₃ : y ^ 4 ≤ 24 * Real.exp y := by
      rw [div_le_iff₀ (by positivity)] at h
      norm_num [Nat.factorial] at h
      linarith
    calc _ ≤ (8 * C.L / δ) ^ 4 * (24 * Real.exp y) := by gcongr
      _ = _ := by ring
  have hnum : ∑ x ∈ Q.image Prod.fst, g x ≤
      100 ^ 4 * (2 + (C.L : ℝ) ^ 8) * (1 + A) * (T ^ 4 * P.depth) := by
    rw [hg]
    refine hsum.trans ?_
    rw [← hT]
    calc _ ≤ 2 * P.depth * (100 * T) ^ 4 * 1 + C.L ^ 8 * 100 ^ 4 * A := by
          refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 ?_)
            (by positivity)) ?_
          · have : 0 ≤ T := by rw [hT]; positivity
            exact neg_nonpos.2 (by positivity)
          · rw [mul_pow, ← mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left hcoll (by positivity)
      _ ≤ 100 ^ 4 * 2 * (T ^ 4 * P.depth) + 100 ^ 4 * (C.L : ℝ) ^ 8 * A * (T ^ 4 * P.depth) := by
          refine add_le_add (le_of_eq (by ring)) ?_
          exact (le_of_eq (by ring)).trans (le_mul_of_one_le_right (by positivity) hV)
      _ ≤ _ := by
          have h₁ : 0 ≤ T ^ 4 * P.depth := zero_le_one.trans hV
          have h₂ : 0 ≤ (C.L : ℝ) ^ 8 * (T ^ 4 * P.depth) := by positivity
          have h₃ : 0 ≤ A * (T ^ 4 * P.depth) := by positivity
          nlinarith
  rw [← hT, ← hA]
  calc _ ≤ ∑ p ∈ Q, g p.1 * Real.exp (-(δ / 4 * T)) := sum_le_sum hterm
    _ ≤ 6 * (100 ^ 4 * (2 + (C.L : ℝ) ^ 8) * (1 + A) * (T ^ 4 * P.depth)) *
        Real.exp (-(δ / 4 * T)) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right
          (hsix.trans (mul_le_mul_of_nonneg_left hnum (by norm_num))) (Real.exp_pos _).le
    _ = _ := by ring

end Label.IsSmallOld

/-! ### The comparison of the first orders -/

variable [CompactSpace G.carrier] [NeZero N] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The first order of the plaquettes in `W_h^{∼2}`** (Core, `prop:wilson-local-complex`, Step B,
(B1)(ii)): there are `δ > 0` and `ϱ`, depending on the numbers `K` and `Kd` only, and for
`M_c ≥ ϱ` there are `ε₀ > 0` and `C₀ ≥ 0`, which depend on none of `M`, the lattice, the label and
the fields, with the following property.  Let `(V, U)` be a base of the last sequence on the support
`X ∩ W⁺`, with data `V` which are regular with the constant `ε ≤ ε₀`, and let `β` be a field with
values in `𝔤`, `‖β‖ ≤ m`, which is `0` except at bonds of `𝐁_0` of the distance of at least `½σ`
from `W_h^{∼2}`.  For a set `Q` of plaquettes of `X ∩ W⁺` contained in `W_h^{∼2}` the sum of the
absolute values of their parts in the first order is at most `C₀ m T⁴ N e^{-δT}`,
`T = LMR_{h+1}`. -/
theorem HasSupportMovedMinimiser.exists_sum_norm_actionFirstOrder_single_le_of_far
    [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ δ ϱ : ℝ, 0 < δ ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc →
      ∃ ε₀ C₀ : ℝ, 0 < ε₀ ∧ 0 ≤ C₀ ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X} {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∀ {V : Data G C.toScales} {U : GField G C.size},
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
        (ℓ.componentSupport X) V ε →
      IsMinimal 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X)
        𝔫.cubeTest.hG 𝔫.cubeTest.a₀v V (SupportField.restrict _ U) →
      ∀ {β : ∀ i, Fin 4 × Site (C.cellNum i) → LieSpace 𝔫.cubeTest.hG} {m : ℝ}, 0 < m →
      (∀ i b, ‖LieSpace.val (β i b)‖ ≤ m) →
      (∀ i (hi : i ≤ C.k) b, LieSpace.val (β i b) ≠ 0 → b ∈ hX.boxBonds hL i hi ∧
        ∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 2, C.M * C.R (P.oldOrder n + 1) *
          C.L ^ (P.oldOrder n + 1) ≤ 2 * dinf x ((C.cells i hi).centre b.2)) →
      ∀ {Q : Finset (Site C.size × Fin 4 × Fin 4)},
      Q ⊆ plaquettesIn (ℓ.componentSupport X) →
      (∀ p ∈ Q, plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.oldNbhd X (P.oldOrder n) 2) →
      ∑ p ∈ Q, ‖(hX.stageLocalSeq hL 𝔫 P.depth).actionFirstOrder 𝔫.cubeTest.hG
          (ℓ.componentSupport X) V U (Kd.Cd * ε) Kd.B₆ (Pi.single p 1)
          ((hX.stageLocalSeq hL 𝔫 P.depth).lieRows 𝔫.cubeTest.hG β)‖ ≤
        C₀ * m * ((C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth *
          Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1))))) := by
  obtain ⟨δ, ϱ, hδ, H⟩ := hS.exists_norm_actionFirstOrder_single_le hK
  refine ⟨δ / 32, max ϱ (summationR1 L (1 / 2) (δ / 2)), by positivity, fun {eMc} hMc hϱ ↦ ?_⟩
  obtain ⟨hϱ₁, hϱ₂⟩ := max_le_iff.1 hϱ
  obtain ⟨ε₀, C₀, hε₀, hC₀, H⟩ := H hMc hϱ₁
  have hc₁ := summationC1_nonneg L (1 / 2) (δ / 2)
  refine ⟨ε₀, C₀ * (24 * (L : ℝ) ^ 4 * (2 * 100 ^ 4) * summationC1 L (1 / 2) (δ / 2)), hε₀,
    by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 n ℓ P X hX ε hε hεε₀ V U hV hU β m hm hβ hfar Q hQ hQW
  classical
  -- the bonds with `β ≠ 0`
  obtain ⟨E, hE⟩ : ∃ E : Finset (Site C.size), E = (hX.boxBondEnds hL).filter fun y ↦
    ∃ b, (hX.stageLocalSeq hL 𝔫 P.depth).lieRows 𝔫.cubeTest.hG β b ≠ 0 ∧
      (hX.stageLocalSeq hL 𝔫 P.depth).lbondCentre b = y := ⟨_, rfl⟩
  have hEX : E ⊆ hX.boxBondEnds hL := hE ▸ filter_subset _ _
  have hEmem b (hb : (hX.stageLocalSeq hL 𝔫 P.depth).lieRows 𝔫.cubeTest.hG β b ≠ 0) :
      (hX.stageLocalSeq hL 𝔫 P.depth).lbondCentre b ∈ E := by
    rw [hE]
    exact mem_filter.2 ⟨Label.IsSmallOld.mem_boxBondEnds.2 ⟨_, b.2.1, _, (hfar _ b.2.1 _ hb).1, _,
      mem_bondEnds.2 (.inl rfl), rfl⟩, b, hb, rfl⟩
  rcases E.eq_empty_or_nonempty with hE₀ | hEne
  · -- without such bonds the first order vanishes
    have h₀ : (hX.stageLocalSeq hL 𝔫 P.depth).lieRows 𝔫.cubeTest.hG β =
        (0 : ℂ) • (hX.stageLocalSeq hL 𝔫 P.depth).lieRows 𝔫.cubeTest.hG β := by
      rw [zero_smul]
      funext b
      by_contra hb
      exact notMem_empty _ (hE₀ ▸ hEmem b hb)
    rw [h₀, sum_eq_zero fun p _ ↦ by rw [DomainSeq.actionFirstOrder_smul, zero_mul, norm_zero]]
    positivity
  -- the distance of a plaquette from these bonds
  obtain ⟨d, hd⟩ : ∃ d : Site C.size × Fin 4 × Fin 4 → ℝ, d = fun p ↦ E.inf' hEne fun y ↦
    (hX.stageLocalSeq hL 𝔫 P.depth).siteDist
      (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq p.1) y := ⟨_, rfl⟩
  have hdT p (hp : p ∈ Q) : (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) / 8 ≤ d p := by
    rw [hd]
    refine le_inf' _ _ fun y hy ↦ ?_
    rw [hE] at hy
    obtain ⟨b, hb, rfl⟩ := (mem_filter.1 hy).2
    obtain ⟨hbox, hdist⟩ := hfar _ b.2.1 _ hb
    have hz := hQW p hp (mem_plaqCorners_self ..)
    exact hX.div_eight_le_siteDist_of_mem_boxBonds hL 𝔫 hz hbox (hdist _ hz)
      (mem_bondEnds.2 (.inl rfl))
  have hterm p (hp : p ∈ Q) := H h𝔫 hε hεε₀ hV hU hm hβ (hQ hp) (d := d p)
    (le_trans (by positivity) (hdT p hp)) fun b hb ↦ by
      rw [hd]
      exact inf'_le _ (hEmem b hb)
  have hsum := (hX.stageLocalSeq hL 𝔫 P.depth).sum_abs_mul_exp_mul_plaqMinLayer_le (δ := δ / 2)
    (by positivity) (by
      rw [h𝔫.L_eq, h𝔫.eMc_eq]
      exact hϱ₂.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
    (Q := Q) (fun p hp ↦ (mem_plaquettesIn.1 (hQ hp)).1) (w := 1) (fun p _ ↦ by simp)
    (hEX.trans (Label.IsSmallOld.boxBondEnds_subset_detB (hL := hL) 𝔫)) (d := d)
    (fun p _ _ ↦ by
      obtain ⟨y, hy, hyd⟩ := exists_mem_eq_inf' hEne fun y ↦
        (hX.stageLocalSeq hL 𝔫 P.depth).siteDist
          (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq p.1) y
      exact ⟨p.1, mem_plaqCorners_self .., y, hy, by rw [hd]; exact hyd.ge⟩)
    (fun p hp _ ↦ hdT p hp)
  have hcard : (#E : ℝ) ≤ 2 * P.depth * (100 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 :=
    (by exact_mod_cast card_le_card hEX : (#E : ℝ) ≤ #(hX.boxBondEnds hL)).trans
      (Label.IsSmallOld.card_boxBondEnds_le (hX := hX) (hL := hL) 𝔫)
  rw [h𝔫.L_eq] at hsum hcard ⊢
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = L * C.M * C.R (P.oldOrder n + 1) := ⟨_, rfl⟩
  rw [← hT] at hsum hcard ⊢
  have he : δ / 2 / 2 * (T / 8) = δ / 32 * T := by ring
  rw [he] at hsum
  calc _ ≤ ∑ p ∈ Q, C₀ * m * (|(1 : Site C.size × Fin 4 × Fin 4 → ℝ) p| *
        Real.exp (-(δ / 2 * d p)) * (C.spacing 0 / C.spacing
          ((hX.stageLocalSeq hL 𝔫 P.depth).plaqMinLayer p)) ^ 4) :=
        sum_le_sum fun p hp ↦ (hterm p hp).trans_eq (by
          rw [Pi.one_apply, abs_one]
          ring)
    _ ≤ C₀ * m * (24 * (L : ℝ) ^ 4 * (2 * P.depth * (100 * T) ^ 4) *
        summationC1 L (1 / 2) (δ / 2) * Real.exp (-(δ / 32 * T))) := by
        rw [← mul_sum]
        gcongr
        exact hsum.trans (by gcongr)
    _ = _ := by ring

/-- A sum with weights of the differences `f - g`, split into two parts: on the first one the sums
of `|f|` and `|g|` are small, and on the second one that of `|f - g|`. -/
private theorem norm_sum_mul_sub_add_sum_le {ι : Type*} {Q₁ Q₂ : Finset ι} {w : ι → ℝ}
    {f g : ι → ℂ} {a b : ℝ} (hw : ∀ p, |w p| ≤ 1) (hf : ∑ p ∈ Q₁, ‖f p‖ ≤ a)
    (hg : ∑ p ∈ Q₁, ‖g p‖ ≤ a) (hfg : ∑ p ∈ Q₂, ‖f p - g p‖ ≤ b) :
    ‖∑ p ∈ Q₁, (w p * f p - w p * g p) + ∑ p ∈ Q₂, (w p * f p - w p * g p)‖ ≤ 2 * a + b := by
  have h (p) : ‖w p * f p - w p * g p‖ ≤ ‖f p - g p‖ := by
    rw [← mul_sub, norm_mul, Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw p)
  have h₁ : ‖∑ p ∈ Q₁, (w p * f p - w p * g p)‖ ≤ a + a := by
    refine (norm_sum_le_of_le _ fun p _ ↦
      (h p).trans (norm_sub_le _ _)).trans ?_
    rw [sum_add_distrib]
    exact add_le_add hf hg
  have h₂ : ‖∑ p ∈ Q₂, (w p * f p - w p * g p)‖ ≤ b :=
    (norm_sum_le_of_le _ fun p _ ↦ h p).trans hfg
  exact (norm_add_le_of_le h₁ h₂).trans_eq (by ring)

/-- **The first order of the action far from the old region, at two bases** (Core,
`prop:wilson-local-complex`, Step B, (B1)(ii), and `prop:wilson-terms`, step (5b)): there are
`δ > 0` and `ϱ`, depending on the numbers `K` and `Kd` only, and for `M_c ≥ ϱ` there are `ε₀ > 0`
and `C₀ ≥ 0`, which depend on none of `M`, the lattice, the label and the fields, with the following
property.  Let `(V₁, U₁)` and `(V₂, U₂)` be bases of the last sequence on `X ∩ W⁺`, with data which
are regular with the constant `ε ≤ ε₀` and agree on the bonds of the layers with no end in
`W_h^{∼1}`, and let `β` be a field with values in `𝔤`, `‖β‖ ≤ m`, which is `0` except at bonds of
`𝐁_0` of the distance of at least `½σ` from `W_h^{∼2}`.  For a weight `|w| ≤ 1` the first orders
in `β` of the action `A_X(w, ·)` at the two bases differ by at most `C₀T⁴Ne^{-δT} m/ε`,
`T = LMR_{h+1}`. -/
theorem HasSupportMovedMinimiser.exists_norm_actionFirstOrder_sub_le_of_far
    [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ δ ϱ : ℝ, 0 < δ ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc →
      ∃ ε₀ C₀ : ℝ, 0 < ε₀ ∧ 0 ≤ C₀ ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X} {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∀ {V₁ V₂ : Data G C.toScales} {U₁ U₂ : GField G C.size},
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
        (ℓ.componentSupport X) V₁ ε →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
        (ℓ.componentSupport X) V₂ ε →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi,
        b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → V₂ i b.1 b.2 = V₁ i b.1 b.2) →
      IsMinimal 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X)
        𝔫.cubeTest.hG 𝔫.cubeTest.a₀v V₁ (SupportField.restrict _ U₁) →
      IsMinimal 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X)
        𝔫.cubeTest.hG 𝔫.cubeTest.a₀v V₂ (SupportField.restrict _ U₂) →
      ∀ {β : ∀ i, Fin 4 × Site (C.cellNum i) → LieSpace 𝔫.cubeTest.hG} {m : ℝ}, 0 < m →
      (∀ i b, ‖LieSpace.val (β i b)‖ ≤ m) →
      (∀ i (hi : i ≤ C.k) b, LieSpace.val (β i b) ≠ 0 → b ∈ hX.boxBonds hL i hi ∧
        ∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 2, C.M * C.R (P.oldOrder n + 1) *
          C.L ^ (P.oldOrder n + 1) ≤ 2 * dinf x ((C.cells i hi).centre b.2)) →
      ∀ {w : Site C.size × Fin 4 × Fin 4 → ℝ}, (∀ p, |w p| ≤ 1) →
      ‖(hX.stageLocalSeq hL 𝔫 P.depth).actionFirstOrder 𝔫.cubeTest.hG
            (ℓ.componentSupport X) V₁ U₁ (Kd.Cd * ε) Kd.B₆ w
            ((hX.stageLocalSeq hL 𝔫 P.depth).lieRows 𝔫.cubeTest.hG β) -
          (hX.stageLocalSeq hL 𝔫 P.depth).actionFirstOrder 𝔫.cubeTest.hG
            (ℓ.componentSupport X) V₂ U₂ (Kd.Cd * ε) Kd.B₆ w
            ((hX.stageLocalSeq hL 𝔫 P.depth).lieRows 𝔫.cubeTest.hG β)‖ ≤
        C₀ * (m / ε) * ((C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth *
          Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1))))) := by
  obtain ⟨δ₁, ϱ₁, hδ₁, H₁⟩ := hS.exists_sum_norm_actionFirstOrder_single_le_of_far hK
  obtain ⟨δ₂, ϱ₂, hδ₂, H₂⟩ := hS.exists_norm_actionFirstOrder_single_sub_le hK
  refine ⟨min δ₁ (δ₂ / 8), max (max ϱ₁ ϱ₂) (32 * Real.log L / (27 * δ₂)), by positivity,
    fun {eMc} hMc hϱ ↦ ?_⟩
  simp only [max_le_iff] at hϱ
  obtain ⟨⟨hϱ₁, hϱ₂⟩, hϱ₃⟩ := hϱ
  obtain ⟨ε₁, C₁, hε₁, hC₁, H₁⟩ := H₁ hMc hϱ₁
  obtain ⟨ε₂, C₂, hε₂, hC₂, H₂⟩ := H₂ hMc hϱ₂
  refine ⟨min (min ε₁ ε₂) 1, 2 * C₁ + C₂ * (6 * (100 ^ 4 * (2 + (L : ℝ) ^ 8)) *
    (1 + 24 * (8 * L / (δ₂ / 2)) ^ 4)), by positivity,
    by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX ε hε hεle V₁ V₂ U₁ U₂ hV₁ hV₂ hV hU₁ hU₂ β m hm hβ hfar w hw
  simp only [le_min_iff] at hεle
  obtain ⟨⟨hεε₁, hεε₂⟩, hε₀⟩ := hεle
  classical
  rw [DomainSeq.actionFirstOrder_eq_sum w, DomainSeq.actionFirstOrder_eq_sum w,
    ← sum_sub_distrib,
    ← sum_filter_add_sum_filter_not _ fun p : Site C.size × Fin 4 × Fin 4 ↦
      plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.oldNbhd X (P.oldOrder n) 2]
  -- the plaquettes in `W_h^{∼2}`
  have hnear {V : Data G C.toScales} {U : GField G C.size} (hV₀ : IsRegularData 𝔫.cubeTest.hr
        (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X) V ε)
      (hU₀ : IsMinimal 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
        (ℓ.componentSupport X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v V
        (SupportField.restrict _ U)) :=
    H₁ h𝔫 hε hεε₁ hV₀ hU₀ hm hβ hfar (Q := (plaquettesIn (ℓ.componentSupport X)).filter
      fun p ↦ plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.oldNbhd X (P.oldOrder n) 2)
      (filter_subset _ _) fun p hp ↦ (mem_filter.1 hp).2
  have hn₁ := hnear hV₁ hU₁
  have hn₂ := hnear hV₂ hU₂
  -- the other plaquettes
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (plaquettesIn (ℓ.componentSupport X)).filter
    fun p ↦ ¬plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.oldNbhd X (P.oldOrder n) 2 := ⟨_, rfl⟩
  have hQX : Q ⊆ plaquettesIn (ℓ.componentSupport X) := hQ ▸ filter_subset _ _
  have hcorner p (hp : p ∈ Q) : plaqCorners p.1 p.2.1 p.2.2 ⊆
      siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 2)ᶜ 1 := by
    rw [hQ] at hp
    exact Label.IsSmallOld.plaqCorners_subset_siteNbhd_compl_oldNbhd
      (mem_plaquettesIn.1 (mem_filter.1 hp).1).1.ne (mem_filter.1 hp).2
  have hterm p (hp : p ∈ Q) := by
    obtain ⟨hlt, hpX⟩ := mem_plaquettesIn.1 (hQX hp)
    exact H₂ h𝔫 h𝔱 hε hεε₂ hV₁ hV₂ hV hU₁ hU₂ hm hβ (p := p)
      (mem_plaquettesIn.2 ⟨hlt, subset_inter (hpX.trans (ℓ.componentSupport_subset X))
        ((hcorner p hp).trans hX.siteNbhd_compl_oldNbhd_two_subset)⟩)
      (d := hX.boxHoleDist hL 𝔫 p.1) (hX.boxHoleDist_nonneg hL 𝔫 p.1) fun i hi b hb ↦
        hX.boxHoleDist_le_siteDist hL 𝔫
          (ℓ.componentSupport_subset X (hpX (mem_plaqCorners_self ..)))
          (hcorner p hp (mem_plaqCorners_self ..)) hi hb
  have hfarsum := hX.sum_plaquettes_mul_exp_boxHoleDist_le hL 𝔫 (δ := δ₂ / 2) (by positivity) (by
    rw [h𝔫.L_eq, h𝔫.eMc_eq]
    rw [div_le_iff₀ (by positivity)] at hϱ₃
    push_cast
    linarith) (hQX.trans (plaquettesIn_mono (ℓ.componentSupport_subset X)))
    fun p hp ↦ hcorner p hp (mem_plaqCorners_self ..)
  rw [← hQ]
  rw [h𝔫.L_eq] at hn₁ hn₂ hfarsum ⊢
  -- the numbers
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = L * C.M * C.R (P.oldOrder n + 1) := ⟨_, rfl⟩
  rw [← hT] at hn₁ hn₂ hfarsum ⊢
  have hT₀ : 0 ≤ T := by rw [hT]; positivity
  have hmε : m ≤ m / ε := by
    rw [le_div_iff₀ hε]
    exact mul_le_of_le_one_right hm.le hε₀
  obtain ⟨A, hA⟩ : ∃ A, A = T ^ 4 * P.depth * Real.exp (-(min δ₁ (δ₂ / 8) * T)) := ⟨_, rfl⟩
  have hA₀ : 0 ≤ A := by rw [hA]; positivity
  have he {δ' : ℝ} (h : min δ₁ (δ₂ / 8) ≤ δ') : T ^ 4 * P.depth * Real.exp (-(δ' * T)) ≤ A := by
    rw [hA]
    gcongr
  have hn {s : ℝ} (hs : s ≤ C₁ * m * (T ^ 4 * P.depth * Real.exp (-(δ₁ * T)))) :
      s ≤ C₁ * (m / ε) * A :=
    hs.trans (mul_le_mul (mul_le_mul_of_nonneg_left hmε hC₁) (he (min_le_left _ _))
      (by positivity) (by positivity))
  rw [← hA]
  have hfar₂ := (sum_le_sum hterm).trans_eq (sum_congr rfl fun p _ ↦ mul_assoc _ _ _)
  rw [← mul_sum] at hfar₂
  have hfar₂ := hfar₂.trans (mul_le_mul_of_nonneg_left (hfarsum.trans (mul_le_mul_of_nonneg_left
    (he ((min_le_right _ _).trans_eq (by ring))) (by positivity))) (by positivity))
  exact (norm_sum_mul_sub_add_sum_le hw (hn hn₁) (hn hn₂) hfar₂).trans_eq (by ring)

end CoreLean.WilsonLoop
