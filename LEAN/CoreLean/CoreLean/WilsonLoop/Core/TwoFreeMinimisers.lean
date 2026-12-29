module

public import CoreLean.WilsonLoop.Core.BoxBackgroundExtension
public import CoreLean.WilsonLoop.Core.FreeDataHessian
public import CoreLean.WilsonLoop.Core.MinimalSequenceCollar
public import CoreLean.WilsonLoop.Core.StepPlaquettes
public import CoreLean.WilsonLoop.Core.SupportFieldRestrict
public import CoreLean.WilsonLoop.Core.SupportRestrictAverages
public import CoreLean.WilsonLoop.Core.TopLayerScale
public import CoreLean.WilsonLoop.Core.TreatedBoxRegion
public import CoreLean.WilsonLoop.GaugeGroup.LieSpace

/-!
# Minimisers with free data compared through their fields — `lem:box-plaquettes`

The two comparisons in the proof of `lem:box-plaquettes` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`), for the minimiser `U_{n,Z}(V)` of the minimal sequence
of a region `Z` with the data of a field `V` of `T^{(n)}` (`CubeTestParams.freeMinimiser`). Both
apply `lem:two-minimisers`(ii), the hypothesis `MinimiserConstants.TwoMinimisersComparison`, to data
which differ on a set of bonds far from the plaquette
(`TwoMinimisersComparison.plaqDev_le_of_bondDeviation_le`, `Core/StepPlaquettes.lean`).

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.TwoMinimisersComparison.plaqDev_freeMinimiser_le`: the
  plaquettes of `U_{n,Z}(V')` and `U_{n,Z}(V)` for fields which differ on the bonds of a box `Λ`;
  `TwoMinimisersComparison.plaqDev_freeMinimiser_le_of_mem_freeCriticalSet`: for `V'` in the
  critical orbit of `prop:free-data` and `V = V^e`.
* `CoreLean.WilsonLoop.MinimiserConstants.TwoMinimisersComparison.plaqDev_freeMinimiser_le_of_cube`:
  the plaquettes of `U_{n,Z}(V')` near a cube `□` at which the plaquette test is small.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.isCritical_restrict_freeMinimiser`: the
  restriction of `U_{n,Z}(V)` to `□^{∼4}` is critical for its averages.
* `CoreLean.WilsonLoop.two_mul_le_siteDist_of_mem_layerBonds_cubeSeq`: the lower layers of the
  problem of a cube are far from `□^∼`.

## References

* Core, `lem:box-plaquettes`, `lem:two-minimisers`(ii), `prop:free-data`(ii), `prop:comparison`(i),
  `def:cube-minimiser`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-! ### Preparations -/

/-- **The plaquettes in `W ⊆ Z` of a field on `Z` are those of its restriction to `W`**, for all
the continuations. -/
theorem SupportField.plaqDev_extend_restrict_extend {m : ℕ} [NeZero m] {W Z : Finset (Site m)}
    (hWZ : W ⊆ Z) (U : SupportField G Z) (B B' B'' : GField G m) {p : Site m × Fin 4 × Fin 4}
    (hp : plaqCorners p.1 p.2.1 p.2.2 ⊆ W) :
    plaqDev ((SupportField.restrict W (U.extend B)).extend B') p = plaqDev (U.extend B'') p :=
  (plaqDev_congr ((SupportField.eqOnBondsIn_toConfig_extend_restrict W _ B').mono hp)).trans
    (plaqDev_congr ((SupportField.eqOnBondsIn_extend B B'' U).mono (hp.trans hWZ)))

variable {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {Z : Finset (Site C.size)}

/-- **The plaquettes of a field at the plaquette test, in the units of the order `n`** (Core,
`def:cube-minimiser`(ii)): `(a_n/a_0)² |U(∂p) - 1| ≤ α` for the plaquettes `p` in the tested set,
where the plaquette value is at most `α`. -/
theorem CubeSystem.pow_sq_mul_plaqDev_le_of_plaqTestValue_le
    {T : Finset (Site C.size)} (hT : T ⊆ Z) {U : SupportField G Z} {α : ℝ} (hα : 0 ≤ α)
    (h : C.plaqTestValue n T U ≤ ENNReal.ofReal α) (B : GField G C.size) {x : Site C.size}
    {μ ν : Fin 4} (hx : plaqCorners x μ ν ⊆ T) :
    ((C.L : ℝ) ^ n) ^ 2 * plaqDev (U.extend B) (x, μ, ν) ≤ α :=
  calc _ ≤ ((C.L : ℝ) ^ n) ^ 2 * (α * (C.spacing 0 / C.spacing n) ^ 2) :=
        mul_le_mul_of_nonneg_left (C.plaqDev_extend_le_of_plaqTestValue_le n hT hα h B hx)
          (sq_nonneg _)
    _ = α := by rw [mul_left_comm, pow_right_comm, mul_comm (((C.L : ℝ) ^ 2) ^ n),
          C.spacing_zero_div_sq_mul_pow, mul_one]

/-- **The lower layers of the problem of a cube are far from `□^∼`** (Core, the proof of
`lem:box-plaquettes`): for `M₁ ≤ M_c ≤ M₂` and `R_n ≥ 21` the ends of the bonds of the layers
`i < n` of the minimal sequence of `□^{∼4}` are at the weighted distance at least `2 M₂ R_n` from
the points of `□^∼`. They lie within `(20 M_c + 1) a_n` of the complement of `□^{∼4}`, from which
`□^∼` has the distance `3 M₂ R_n a_n`; the Core has `4 M_c` for `20 M_c`, as its `L` is large. -/
theorem two_mul_le_siteDist_of_mem_layerBonds_cubeSeq {eMc M₁ : ℕ}
    {heMc : eMc ≤ C.mT} (hM₁ : M₁ ≤ C.L ^ eMc)
    (hM₂ : eMc ≤ C.eM₂) (hR : 21 ≤ C.R n) {c : (C.s n hn).Idx} {i : ℕ} (hin : i < n)
    {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (cubeSeq C eMc M₁ heMc n hn c).layerBonds i hi) {y : Site (C.cellNum i)}
    (hy : y ∈ bondEnds b) {z : Site C.size} (hz : z ∈ cubeSupport C n hn c 1) :
    (2 * (C.M₂ * C.R n) : ℝ) ≤ (cubeSeq C eMc M₁ heMc n hn c).siteDist
      (SmallFieldBlocks.bc (cubeSeq C eMc M₁ heMc n hn c).toDomSeq z)
      ((C.cells i hi).centre y) := by
  set D' := cubeSeq C eMc M₁ heMc n hn c with hD'
  have hΩs : D'.Ω (n + 1) = ∅ := cubeSeq_Ω_succ ..
  have hsc : D'.toDomSeq.sc z = n :=
    D'.toDomSeq.sc_eq_of_mem_of_succ_eq_empty
      (D'.mem_toDomSeq_Ω.2 (cubeSupport_subset_cubeSeq_Ω C hM₁ hM₂ (by omega) hz))
      (by rw [DomainSeq.toDomSeq_Ω, hΩs, coe_empty])
  refine le_trans ?_ (D'.dinf_div_pow_le_siteDist hΩs _ _)
  have hcol := (DomainSeq.mem_collarBonds.1
    (layerBonds_minimalSeq_subset_collarBonds hM₁ hin.ne hi hb)).2
  obtain ⟨w, hw, hyw⟩ := mem_siteNbhd.1 (Scales.centre_mem_siteNbhd_of_mem_bondsMeeting hcol hy)
  obtain ⟨w', hw', hww'⟩ := mem_siteNbhd.1 hw
  have hdist := (C.m n hn).distGE_unionSites_enlargeIter
    (CubeGrid.refine (C.m n hn) (C.s n hn) {c}) 1 3 z hz w' hw'
  have hLn : 0 < C.L ^ n := pow_pos C.L_pos _
  have h₁ : Blocks.dinf z (SmallFieldBlocks.bc D'.toDomSeq z) ≤ C.L ^ n / 2 := by
    have := SmallFieldBlocks.dinf_bc_le D'.toDomSeq z
    rw [hsc] at this
    exact this.trans (Nat.div_le_div_right (Nat.sub_le _ _))
  have h₂ := Blocks.dinf_triangle z (SmallFieldBlocks.bc D'.toDomSeq z) w'
  have h₃ := Blocks.dinf_triangle (SmallFieldBlocks.bc D'.toDomSeq z) ((C.cells i hi).centre y) w'
  have h₄ := Blocks.dinf_triangle ((C.cells i hi).centre y) w w'
  have h₅ : 3 * C.L ^ i ≤ C.L ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hin
    calc 3 * C.L ^ i ≤ C.L * (C.L ^ i * C.L ^ m) := Nat.mul_le_mul C.three_le_L
          (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))
      _ = C.L ^ (i + m + 1) := by ring
  have h₆ : C.L ^ eMc ≤ C.M₂ := Nat.pow_le_pow_right C.L_pos hM₂
  have h₇ : 21 * C.L ^ eMc * C.L ^ n ≤ C.M₂ * C.R n * C.L ^ n := by
    rw [mul_comm 21]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h₆ hR)
  have h₈ : C.L ^ n ≤ C.L ^ eMc * C.L ^ n := Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
  rw [CubeSystem.m_side] at hdist
  have key : 2 * (C.M₂ * C.R n) * C.L ^ n ≤
      Blocks.dinf (SmallFieldBlocks.bc D'.toDomSeq z) ((C.cells i hi).centre y) := by
    have e₁ : 21 * C.L ^ eMc * C.L ^ n = 20 * C.L ^ eMc * C.L ^ n + C.L ^ eMc * C.L ^ n := by ring
    have e₂ : 2 * (C.M₂ * C.R n) * C.L ^ n = 2 * (C.M₂ * C.R n * C.L ^ n) := by ring
    omega
  rw [le_div_iff₀ (by exact_mod_cast hLn)]
  exact_mod_cast key

open GaugeGroup in
/-- **The field `e^{iB}V` deviates from `V` by at most `‖B‖_∞`** on the bonds where `B` is given
(Core, `lem:logarithm`(iii)): `‖e^{iX} - 1‖ ≤ ‖X‖` for `X ∈ 𝔤`. -/
theorem bondDeviation_vary_le [CompactSpace G.carrier] {m : ℕ}
    {T : Finset (Fin 4 × Site m)} (B : T → G.lie) (V : GField G m) {β : ℝ}
    (hB : ∀ c, ‖(B c : Matrix (Fin N) (Fin N) ℂ)‖ ≤ β) {b : Fin 4 × Site m} (hb : b ∈ T) :
    bondDeviation V (GField.vary T B 1 V) b ≤ ENNReal.ofReal β := by
  have hβ : 0 ≤ β := (norm_nonneg _).trans (hB ⟨b, hb⟩)
  rw [bondDeviation_comm, bondDeviation_le_ofReal_iff hβ, GField.vary, GField.glue_of_mem hb,
    mul_inv_cancel_right]
  refine le_trans ?_ (hB ⟨b, hb⟩)
  have := LieSpace.norm_expChart_sub_one_le (hG := G.lieInput_of_compactSpace)
    (LieSpace.mk (B ⟨b, hb⟩).1 (B ⟨b, hb⟩).2)
  rwa [LieSpace.coe_expChart, LieSpace.val_mk, ← mul_one Complex.I, ← Complex.ofReal_one,
    ← GaugeGroup.coe_oneParam (B ⟨b, hb⟩).2] at this

namespace MinimiserConstants

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {Kd : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants} {heMc : eMc ≤ C.mT}
  {𝔱 : TransportRule G C.toScales} {Λ : Finset (Site C.size)} {V V' : GField G (C.cellNum n)}

/-! ### Two fields which differ on the bonds of a box -/

/-- **The minimisers with free data of two fields which differ on the bonds of a box** (Core, the
proof of `lem:box-plaquettes`, a plaquette outside `Ω_n`; `lem:two-minimisers`(ii) on the support
`Z`). Let `Λ` be a union of cells in the top domain `Ω_n` of the minimal sequence of `Z`, `V` a
field of `T^{(n)}` with plaquettes in `Z` at most `ε ≤ ε_⋆`, and `V'` a field which agrees with `V`
off the bonds with an end in `Λ` and deviates from it there by at most `β`. Then for a plaquette `p`
of `T^{(0)}` in `Z ∩ Ω_n` at the `ℓ^∞`-distance at least `d` from `Λ`

`(a_n/a_0)² |U_{n,Z}(V')(∂p) - 1|
  ≤ (a_n/a_0)² |U_{n,Z}(V)(∂p) - 1| + 10 C_c e^{-½ δ₂ (d/a_n - 2)} 4 β`.

The bonds with an end in `Λ` are bonds of the layer `n`, and the data agree on the others, the
straight extensions of the two fields agreeing outside `Λ`. -/
theorem TwoMinimisersComparison.plaqDev_freeMinimiser_le
    (h : K.TwoMinimisersComparison hr hG eMc Kd Q) (hK : K.IsMinimalOrbit hr hG) (hL : C.L = L)
    (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) (hZ : (C.pi n hn).IsUnion Z)
    (hΛ : (C.cells n hn).IsUnion Λ)
    (hΛΩ : Λ ⊆ ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z).Ω n)
    (hd : (K.cubeTestParams hr hG C eMc heMc).IsFreeDefined 𝔱 n hn Z V)
    (hd' : (K.cubeTestParams hr hG C eMc heMc).IsFreeDefined 𝔱 n hn Z V') {ε : ℝ} (hε : 0 ≤ ε)
    (hV : C.PlaqSmallOn n hn Z ε V) (hεs : ε ≤ K.εStar Kd eMc)
    (he : V' ∈ GField.extensions (C.bondsMeeting n hn Λ) V) {β : ℝ} (hβ : 0 ≤ β)
    (hdev : ∀ b ∈ C.bondsMeeting n hn Λ, bondDeviation V V' b ≤ ENNReal.ofReal β) (hβr : β ≤ r)
    (hsmall : 4 * β ≤ 8 * Q.Cs * K.B₃ * Q.aCirc) {x : Site C.size} {μ ν : Fin 4} {d : ℝ}
    (hx : plaqCorners x μ ν ⊆ Z ∩ ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z).Ω n)
    (hp : ((C.L : ℝ) ^ n) ^ 2 * plaqDev (((K.cubeTestParams hr hG C eMc heMc).freeMinimiser 𝔱 n hn Z
      V).extend 1) (x, μ, ν) ≤ twoMinimisersThreshold N)
    (hdist : ∀ z ∈ plaqCorners x μ ν, ∀ y ∈ Λ, d ≤ Blocks.dinf z y) :
    ((C.L : ℝ) ^ n) ^ 2 * plaqDev (((K.cubeTestParams hr hG C eMc heMc).freeMinimiser 𝔱 n hn Z
        V').extend 1) (x, μ, ν) ≤
      ((C.L : ℝ) ^ n) ^ 2 * plaqDev (((K.cubeTestParams hr hG C eMc heMc).freeMinimiser 𝔱 n hn Z
        V).extend 1) (x, μ, ν) +
        10 * Q.Cc * (Real.exp (-(Q.δ₂ / 2 * (d / (C.L : ℝ) ^ n - 2))) * (4 * β)) := by
  set P := K.cubeTestParams hr hG C eMc heMc with hP
  set D := P.freeSeq n hn Z with hD
  have hfit : K.Fits D := fits_freeSeq hL hMc
  have H := hK.minimiserHyp_freeSeq hL heMc hMc hM₂ hn hZ
  have hcrit {V} (hd : P.IsFreeDefined 𝔱 n hn Z V) :=
    H.minimalOrbit.isCritical_of_isMinimal H.a₁v_nonneg le_rfl hd.1
      (CubeTestParams.freeMinimiser_spec hd).1
  obtain ⟨hxZ, hxΩ⟩ := subset_inter_iff.1 hx
  have hext (U : SupportField G Z) (F : GField G C.size) :
      plaqDev (U.extend F) (x, μ, ν) = plaqDev (U.extend 1) (x, μ, ν) :=
    plaqDev_congr ((SupportField.eqOnBondsIn_extend F 1 U).mono hxZ)
  have hLn : (0 : ℝ) < (C.L : ℝ) ^ n := pow_pos (by exact_mod_cast C.L_pos) _
  have hΩs : D.Ω (n + 1) = ∅ := P.freeSeq_Ω_succ n hn Z
  have hsc {z} (hz : z ∈ plaqCorners x μ ν) : D.toDomSeq.sc z = n :=
    D.toDomSeq.sc_eq_of_mem_of_succ_eq_empty (D.mem_toDomSeq_Ω.2 (hxΩ hz))
      (by rw [DomainSeq.toDomSeq_Ω, hΩs, coe_empty])
  have hlayer {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ D.layerBonds i hi)
      (hbΛ : b ∈ C.bondsMeeting i hi Λ) : i = n := by
    refine (DomainSeq.le_of_mem_layerBonds hΩs hb).antisymm (not_lt.1 fun hin ↦ ?_)
    obtain ⟨-, h₁, h₂⟩ := D.mem_layerBonds.1 hb
    have := hΛΩ.trans (D.Ω_anti (Nat.succ_le_of_lt hin))
    exact (Scales.mem_bondsMeeting.1 hbΛ).elim (fun h ↦ h₁ (this h)) fun h ↦ h₂ (this h)
  have e (V : GField G (C.cellNum n)) : ((C.L : ℝ) ^ n) ^ 2 * plaqDev ((P.freeMinimiser 𝔱 n hn Z
      V).extend (cubeData C hr n hn V).background) (x, μ, ν) = ((C.L : ℝ) ^ n) ^ 2 *
        plaqDev ((P.freeMinimiser 𝔱 n hn Z V).extend 1) (x, μ, ν) := by rw [hext]
  subst hL
  have key := h.plaqDev_le_of_bondDeviation_le (hG := hG)
    (P.freeSeqSupport (heM₁ := DomainSeq.FitsBlock.eM₁_le_add hfit) K.R₂_pos
      (show 0 < P.M₁ from pow_pos C.L_pos _) hMc hM₂ hZ)
    hfit le_rfl le_rfl (hcrit hd) (hcrit hd') ((P.isRegularData_cubeData_freeSeq hV hε
      (hZ.of_dvd (C.cells_side_dvd_pi hn))).mono hεs)
    (fun i ↦ {b | ∃ hi : i ≤ C.k, b ∈ C.bondsMeeting i hi Λ}) (fun i hi b hb hbO _ _ ↦ ?_) hβ
    (fun i hi b hb hbO _ _ ↦ ?_) hβr (by linarith) (j := n) (d := d / (C.L : ℝ) ^ n - 2) hxZ
    (fun z hz ↦ (hsc hz).ge) ((e V).trans_le hp) fun z hz i hi b hb hbO _ _ y hy ↦ ?_
  · refine (e V').symm.trans_le (key.trans (add_le_add (e V).le ?_))
    have := mul_nonneg (mul_nonneg Q.Cc_nonneg
      (Real.exp_pos (-(Q.δ₂ / 2 * (d / (C.L : ℝ) ^ n - 2)))).le) hβ
    linarith
  · -- off the bonds with an end in `Λ` the data agree
    have hin := DomainSeq.le_of_mem_layerBonds hΩs hb
    have hbΛ : (C.cells i hi).centre b.2 ∈ Λᶜ ∧ (C.cells i hi).centre (b.2 + unit _ b.1) ∈ Λᶜ := by
      rw [mem_compl, mem_compl, ← not_or, ← Scales.mem_bondsMeeting]
      exact fun h ↦ hbO ⟨hi, h⟩
    have hVV : EqOnBondsIn (n := C.cellNum n) ((C.cells n hn).pointsIn Λᶜ) V' V := by
      refine fun c hc ↦ he c ?_
      obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hc
      rw [Scales.mem_bondsMeeting, not_or]
      exact ⟨mem_compl.1 (CubeGrid.mem_pointsIn.1 h₁), mem_compl.1 (CubeGrid.mem_pointsIn.1 h₂)⟩
    exact Data.eqOnBondsUpTo_iff.1 (hVV.eqOnBondsUpTo_cubeData hr hΛ.compl) i hi hin b
      (mem_bondsIn.2 ⟨CubeGrid.mem_pointsIn.2 hbΛ.1, CubeGrid.mem_pointsIn.2 hbΛ.2⟩)
  · -- a bond of a layer with an end in `Λ` is a bond of the layer `n`
    obtain ⟨_, hbΛ⟩ := hbO
    obtain rfl := hlayer hi hb hbΛ
    rw [cubeData_self, cubeData_self]
    exact hdev b hbΛ
  · obtain ⟨_, hbΛ⟩ := hbO
    obtain rfl := hlayer hi hb hbΛ
    refine le_trans ?_ (D.dinf_div_pow_le_siteDist hΩs _ _)
    obtain ⟨w, hwΛ, hyw⟩ := mem_siteNbhd.1 (Scales.centre_mem_siteNbhd_of_mem_bondsMeeting hbΛ hy)
    have h₁ : Blocks.dinf z (SmallFieldBlocks.bc D.toDomSeq z) ≤ C.L ^ i := by
      have := (SmallFieldBlocks.dinf_bc_lt D.toDomSeq z).le
      rwa [hsc hz] at this
    have h₂ := Blocks.dinf_triangle z (SmallFieldBlocks.bc D.toDomSeq z) ((C.cells i hi).centre y)
    have h₃ := Blocks.dinf_triangle z ((C.cells i hi).centre y) w
    have h₄ : (Blocks.dinf z w : ℝ) ≤
        Blocks.dinf (SmallFieldBlocks.bc D.toDomSeq z) ((C.cells i hi).centre y) +
          2 * (C.L : ℝ) ^ i := by
      have : Blocks.dinf z w ≤
        Blocks.dinf (SmallFieldBlocks.bc D.toDomSeq z) ((C.cells i hi).centre y) + 2 * C.L ^ i := by
        omega
      exact_mod_cast this
    rw [sub_le_iff_le_add, div_le_iff₀ hLn, add_mul, div_mul_cancel₀ _ hLn.ne']
    exact (hdist z hz w hwΛ).trans h₄

/-- **The plaquettes at the critical extensions, off the box** (Core, the proof of
`lem:box-plaquettes`, a plaquette outside `Ω_n`): `plaqDev_freeMinimiser_le` for the extension `V^e`
of `prop:free-data` and *any* element `V'` of the critical orbit. The norms of the plaquettes are
those at another element of the orbit, and one of them is `e^{iB}V^e` with `‖B‖_∞ ≤ B₈ M⁶ ε`
(`prop:free-data`(ii)). -/
theorem TwoMinimisersComparison.plaqDev_freeMinimiser_le_of_mem_freeCriticalSet
    (h : K.TwoMinimisersComparison hr hG eMc Kd Q) (hK : K.IsMinimalOrbit hr hG) (hL : C.L = L)
    (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) (hZ : (C.pi n hn).IsUnion Z)
    (hΛ : (C.cells n hn).IsUnion Λ)
    (hΛΩ : Λ ⊆ ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z).Ω n)
    {Ve : GField G (C.cellNum n)} {ε s B₈ : ℝ} (hB₈ : 0 ≤ B₈)
    (hfree : (K.cubeTestParams hr hG C eMc heMc).FreeDataProperty 𝔱 n hn Z Λ V Ve ε s B₈)
    (hd : (K.cubeTestParams hr hG C eMc heMc).IsFreeDefined 𝔱 n hn Z Ve) (hε : 0 ≤ ε)
    (hVe : C.PlaqSmallOn n hn Z ε Ve) (hεs : ε ≤ K.εStar Kd eMc)
    (he : Ve ∈ GField.extensions (C.bondsMeeting n hn Λ) V)
    (hβr : B₈ * (C.M : ℝ) ^ 6 * ε ≤ r)
    (hsmall : 4 * (B₈ * (C.M : ℝ) ^ 6 * ε) ≤ 8 * Q.Cs * K.B₃ * Q.aCirc)
    (hV' : V' ∈ (K.cubeTestParams hr hG C eMc heMc).freeCriticalSet 𝔱 n hn Z Λ s V)
    {x : Site C.size} {μ ν : Fin 4} {d : ℝ}
    (hx : plaqCorners x μ ν ⊆ Z ∩ ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z).Ω n)
    (hp : ((C.L : ℝ) ^ n) ^ 2 * plaqDev (((K.cubeTestParams hr hG C eMc heMc).freeMinimiser 𝔱 n hn Z
      Ve).extend 1) (x, μ, ν) ≤ twoMinimisersThreshold N)
    (hdist : ∀ z ∈ plaqCorners x μ ν, ∀ y ∈ Λ, d ≤ Blocks.dinf z y) :
    ((C.L : ℝ) ^ n) ^ 2 * plaqDev (((K.cubeTestParams hr hG C eMc heMc).freeMinimiser 𝔱 n hn Z
        V').extend 1) (x, μ, ν) ≤
      ((C.L : ℝ) ^ n) ^ 2 * plaqDev (((K.cubeTestParams hr hG C eMc heMc).freeMinimiser 𝔱 n hn Z
        Ve).extend 1) (x, μ, ν) +
        10 * Q.Cc * (Real.exp (-(Q.δ₂ / 2 * (d / (C.L : ℝ) ^ n - 2))) *
          (4 * (B₈ * (C.M : ℝ) ^ 6 * ε))) := by
  obtain ⟨W, hW, hWe⟩ := hfree.exists_eq_on_entryBonds
  obtain ⟨B, hB, hWB⟩ := hfree.eq_vary W hW hWe
  obtain ⟨V₀, hV₀⟩ := hfree.orbit
  obtain ⟨u₁, -, hu₁⟩ := Scales.mem_boxOrbit_iff.1 (hV₀ ▸ hW)
  obtain ⟨u₂, -, hu₂⟩ := Scales.mem_boxOrbit_iff.1 (hV₀ ▸ hV')
  have H := (hK.minimiserHyp_freeSeq hL heMc hMc hM₂ hn hZ).toMinimiserUniquenessHyp
  have hxZ := (subset_inter_iff.1 hx).1
  have hu (u) := CubeTestParams.plaqDev_freeMinimiser_smul (𝔱 := 𝔱) H u V₀ (p := (x, μ, ν)) hxZ
  have hred := (hu u₂).trans (hu u₁).symm
  rw [hu₁, hu₂] at hred
  rw [hred]
  exact h.plaqDev_freeMinimiser_le hK hL hMc hM₂ hZ hΛ hΛΩ hd (hfree.isFreeDefined W hW.1) hε hVe
    hεs (fun b hb ↦ (hW.1.1 b hb).trans (he b hb).symm) (by positivity)
    (fun b hb ↦ hWB ▸ bondDeviation_vary_le B Ve hB hb) hβr hsmall hx hp hdist

/-! ### The comparison with the minimiser of a cube -/

/-- **The minimiser with free data is critical on a cube for its averages** (Core, the proof of
`lem:box-plaquettes`, "a minimal configuration for its averages"; `prop:comparison`(i)), for a cube
with `□^{∼4}` in `Z` and in the top domain of the minimal sequence of `Z`: the domains of the
minimal sequence of `□^{∼4}` then lie in those of `Z`. -/
theorem IsMinimalOrbit.isCritical_restrict_freeMinimiser (hK : K.IsMinimalOrbit hr hG)
    (hL : C.L = L) (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂)
    (hZ : (C.pi n hn).IsUnion Z) {c : (C.s n hn).Idx}
    (hcZ : cubeSupport C n hn c 4 ⊆
      Z ∩ ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z).Ω n)
    (hd : (K.cubeTestParams hr hG C eMc heMc).IsFreeDefined 𝔱 n hn Z V) (B : GField G C.size) :
    IsCritical hr (cubeSeq C eMc K.M₁ heMc n hn c) (cubeSupport C n hn c 4) hG K.a₀v
      (Data.averages hr (((K.cubeTestParams hr hG C eMc heMc).freeMinimiser 𝔱 n hn Z V).extend B))
      (SupportField.restrict (cubeSupport C n hn c 4)
        (((K.cubeTestParams hr hG C eMc heMc).freeMinimiser 𝔱 n hn Z V).extend B)) := by
  obtain ⟨hWZ, hWΩ⟩ := subset_inter_iff.1 hcZ
  have hfit : K.Fits ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z) := fits_freeSeq hL hMc
  have hfit' : K.Fits (cubeSeq C eMc K.M₁ heMc n hn c) := fits_cubeSeq hL hMc
  have H := hK.minimiserHyp_freeSeq hL heMc hMc hM₂ hn hZ
  have hcrit := H.minimalOrbit.isCritical_of_isMinimal H.a₁v_nonneg le_rfl hd.1
    (CubeTestParams.freeMinimiser_spec hd).1
  have hΩ (m : ℕ) : (cubeSeq C eMc K.M₁ heMc n hn c).Ω m ⊆
      ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z).Ω m := by
    have h := DomainSeq.localisedSeq_eq_minimalSeq (eMc := eMc) (M₁ := K.M₁) (heMc := heMc)
      (heMc_le := le_rfl) (hR := le_rfl) (hp := hn) hWΩ
    exact (congrArg (fun D ↦ DomainSeq.Ω D m) h).symm.trans_subset
      (DomainSeq.localisedSeq_Ω_subset m)
  subst hL
  have hRL := hfit.four_mul_L_le
  have hRL' := hfit'.four_mul_L_le
  refine IsCritical.restrict_averages_of_Ω_subset (W₁ := Z) hΩ (by omega) (by omega)
    (((K.cubeTestParams hr hG C eMc heMc).freeSeqSupport
      (heM₁ := DomainSeq.FitsBlock.eM₁_le_add hfit) K.R₂_pos
      (show 0 < C.L ^ K.eM₁ from pow_pos C.L_pos _) hMc hM₂ hZ).hasCollar hfit.two_le_R₂_mul)
    ((cubeSeqSupport C (heM₁ := DomainSeq.FitsBlock.eM₁_le_add hfit') K.R₂_pos hMc
      hM₂).hasCollar hfit'.two_le_R₂_mul) hWZ (V := cubeData C hr n hn V) ?_
  rw [SupportField.restrict_extend]
  exact hcrit

/-- **The plaquettes of the minimiser with free data on a tested cube** (Core, the proof of
`lem:box-plaquettes`, a plaquette with a corner in `Ω_n`; `lem:two-minimisers`(ii) on the support
`□^{∼4}`). Let `□` be a cube of `𝗌_n` with `□^{∼4}` in `Z` and in the top domain of the minimal
sequence of `Z`, `V` a field with plaquettes in `□^{∼4}` at most `ε ≤ ε_⋆` and with the plaquette
test `f_□(V) ≤ a`, and `V'` a field equal to `V` in `□^{∼4}` at which `U_{n,Z}(V')` is defined and
whose averages of the orders `i < n` deviate in `□^{∼4}` by at most `β` from the data of `V'`. Then
for the plaquettes `p` of `T^{(0)}` in `□^∼`

`(a_n/a_0)² |U_{n,Z}(V')(∂p) - 1| ≤ a + 10 C_c e^{-δ₂ M₂ R_n} 4 β`.

On the layer `n` both sets of data are `V`; the lower layers are at the weighted distance `2 M₂ R_n`
from `□^∼` (`two_mul_le_siteDist_of_mem_layerBonds_cubeSeq`). -/
theorem TwoMinimisersComparison.plaqDev_freeMinimiser_le_of_cube
    (h : K.TwoMinimisersComparison hr hG eMc Kd Q) (hK : K.IsMinimalOrbit hr hG) (hL : C.L = L)
    (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) (hZ : (C.pi n hn).IsUnion Z)
    (hR : 21 ≤ C.R n) {c : (C.s n hn).Idx}
    (hcZ : cubeSupport C n hn c 4 ⊆
      Z ∩ ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z).Ω n)
    (hd' : (K.cubeTestParams hr hG C eMc heMc).IsFreeDefined 𝔱 n hn Z V')
    (he : EqOnBondsIn (n := C.cellNum n) ((C.cells n hn).pointsIn (cubeSupport C n hn c 4)) V' V)
    {ε : ℝ} (hε : 0 ≤ ε) (hV : C.PlaqSmallOn n hn (cubeSupport C n hn c 4) ε V)
    (hεs : ε ≤ K.εStar Kd eMc) {a : ℝ} (ha : 0 ≤ a)
    (ht : (K.cubeTestParams hr hG C eMc heMc).test n hn c V ≤ ENNReal.ofReal a)
    (hap : a ≤ twoMinimisersThreshold N) {β : ℝ} (hβ : 0 ≤ β)
    (hdev : ∀ i (hi : i ≤ C.k), i < n → ∀ b ∈ C.bondsWithin i hi (cubeSupport C n hn c 4),
      bondDeviation (cubeData C hr n hn V' i) (fieldAverage C.toScales hr i hi
        (((K.cubeTestParams hr hG C eMc heMc).freeMinimiser 𝔱 n hn Z V').extend
          (cubeData C hr n hn V').background)) b ≤ ENNReal.ofReal β) (hβr : β ≤ r)
    (hsmall : 4 * β ≤ 8 * Q.Cs * K.B₃ * Q.aCirc) {x : Site C.size} {μ ν : Fin 4}
    (hx : plaqCorners x μ ν ⊆ cubeSupport C n hn c 1) :
    ((C.L : ℝ) ^ n) ^ 2 * plaqDev (((K.cubeTestParams hr hG C eMc heMc).freeMinimiser 𝔱 n hn Z
        V').extend 1) (x, μ, ν) ≤
      a + 10 * Q.Cc * (Real.exp (-(Q.δ₂ * (C.M₂ * C.R n))) * (4 * β)) := by
  have hreg := (isRegularCubeData_of_cubeTest_ne_top
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht)).1
  obtain ⟨U, -, hUmin, hUt, -⟩ := hK.exists_cubeTest_eq hL hMc hM₂ hreg
  have hU := (hK.minimiserHyp_cubeSeq hL hMc hM₂ c).minimalOrbit.isCritical_of_isMinimal
    K.a₁v_pos.le le_rfl hreg hUmin
  have hUa : cubeTestValue C n hn c U ≤ ENNReal.ofReal a := hUt.symm.trans_le ht
  have hcrit' := hK.isCritical_restrict_freeMinimiser hL hMc hM₂ hZ hcZ hd'
    (cubeData C hr n hn V').background
  have hmem := (CubeTestParams.freeMinimiser_spec hd').1.1.2
  have hM₁ : K.M₁ ≤ C.L ^ eMc := (Nat.le_mul_of_pos_left _ K.R₂_pos).trans hMc
  have hfit' : K.Fits (cubeSeq C eMc K.M₁ heMc n hn c) := fits_cubeSeq hL hMc
  have h14 : cubeSupport C n hn c 1 ⊆ cubeSupport C n hn c 4 :=
    cubeSupport_mono C n hn c (by norm_num)
  have hΩs : (cubeSeq C eMc K.M₁ heMc n hn c).Ω (n + 1) = ∅ := cubeSeq_Ω_succ ..
  have hcells : (C.cells n hn).IsUnion (cubeSupport C n hn c 4) := isUnion_cubeSupport C n hn c 4
  have hdd (i : ℕ) (hi : i ≤ C.k) (hin : i < n) {b : Fin 4 × Site (C.cellNum i)}
      (hb : b ∈ bondsIn ((C.cells i hi).pointsIn (cubeSupport C n hn c 4))) :
      cubeData C hr n hn V i b.1 b.2 = cubeData C hr n hn V' i b.1 b.2 :=
    (Data.eqOnBondsUpTo_iff.1 (he.eqOnBondsUpTo_cubeData hr hcells) i hi hin.le b hb).symm
  have hsc : ∀ z ∈ plaqCorners x μ ν,
      n ≤ (cubeSeq C eMc K.M₁ heMc n hn c).toDomSeq.sc z := fun z hz ↦
    ((cubeSeq C eMc K.M₁ heMc n hn c).toDomSeq.mem_iff _ _).1 (DomainSeq.mem_toDomSeq_Ω _ |>.2
      (cubeSupport_subset_cubeSeq_Ω C hM₁ hM₂ (by omega) (hx hz)))
  have hUp : ((C.L : ℝ) ^ n) ^ 2 * plaqDev (U.extend (cubeData C hr n hn V).background)
      (x, μ, ν) ≤ a := C.pow_sq_mul_plaqDev_le_of_plaqTestValue_le h14 ha hUa _ hx
  subst hL
  have key := h.plaqDev_le_of_bondDeviation_le (hG := hG)
    (cubeSeqSupport C (heM₁ := DomainSeq.FitsBlock.eM₁_le_add hfit') K.R₂_pos hMc hM₂)
    hfit' le_rfl le_rfl hU hcrit' ((hV.isRegularData_cubeData hr _ hε hcells hΩs).mono hεs)
    (fun i ↦ {b | i < n}) (fun i hi b hb hbO hb₁ hb₂ ↦ ?_) hβ
    (fun i hi b hb hbO hb₁ hb₂ ↦ ?_) hβr (by linarith) (j := n) (d := 2 * (C.M₂ * C.R n))
    (hx.trans h14) hsc (hUp.trans hap) fun z hz i hi b hb hbO hb₁ hb₂ y hy ↦
      two_mul_le_siteDist_of_mem_layerBonds_cubeSeq hM₁ hM₂ hR hbO hb hy (hx hz)
  · have h₁ := SupportField.plaqDev_extend_restrict_extend (hcZ.trans inter_subset_left)
      ((K.cubeTestParams hr hG C eMc heMc).freeMinimiser 𝔱 n hn Z V')
      (cubeData C hr n hn V').background (Data.averages hr
        (((K.cubeTestParams hr hG C eMc heMc).freeMinimiser 𝔱 n hn Z V').extend
          (cubeData C hr n hn V').background)).background 1 (p := (x, μ, ν)) (hx.trans h14)
    rw [← h₁]
    refine key.trans (add_le_add hUp ?_)
    rw [show Q.δ₂ / 2 * (2 * (C.M₂ * C.R n)) = Q.δ₂ * (C.M₂ * C.R n) by ring]
    have := mul_nonneg (mul_nonneg Q.Cc_nonneg (Real.exp_pos (-(Q.δ₂ * (C.M₂ * C.R n)))).le) hβ
    linarith
  · -- on the layer `n` both sets of data are `V`
    obtain rfl := (DomainSeq.le_of_mem_layerBonds hΩs hb).antisymm (not_lt.1 hbO)
    rw [Data.averages_apply_of_le _ _ hi, cubeData_self]
    exact (fieldAverage_extend_eq_of_mem_fieldsWithData
      ((K.cubeTestParams hr hG C eMc heMc).freeSeq_Ω_succ i hi Z) hmem (hcZ hb₁) (hcZ hb₂)).trans
      (he b (mem_bondsIn.2 ⟨CubeGrid.mem_pointsIn.2 hb₁, CubeGrid.mem_pointsIn.2 hb₂⟩))
  · rw [Data.averages_apply_of_le _ _ hi]
    exact (bondDeviation_congr (hdd i hi hbO (mem_bondsIn.2 ⟨CubeGrid.mem_pointsIn.2 hb₁,
      CubeGrid.mem_pointsIn.2 hb₂⟩)) rfl).trans_le
        (hdev i hi hbO b (Scales.mem_bondsWithin.2 ⟨hb₁, hb₂⟩))

end MinimiserConstants

end CoreLean.WilsonLoop
