module

public import CoreLean.WilsonLoop.Core.AverageTranslation
public import CoreLean.WilsonLoop.Core.AveragedPlaquettes
public import CoreLean.WilsonLoop.Core.BlockCentre
public import CoreLean.WilsonLoop.Core.UnitGaugeFixingMap
public import CoreLean.WilsonLoop.GaugeGroup.LieL2Ad

/-!
# The rotation of the gauge parameters by the transports of the blocks

Supplement `S-prop:current-terms`(b): the residual gauge directions "shift the linear part
`B̃'(y, x)` … by `-i Ad(V^{(k)}(y, x)) ω(x)`, which is orthogonal at real `V^{(k)}`" (the factor
`-i` is a slip of the source: the shift along `u_t = e^{itω}` is `-(Ad(V(y, x)) ω(x) - ω(y))`,
`unitGaugeFixingMap_covariantDerivative`).  On the unit lattice `(ℤ/Lm)⁴`, `L` odd, the blocks
`B(y) = {L y + x}` of the sites `y` of the block lattice partition the sites (`blockEquiv`).  At a
field `V` whose transports `V(y, x)` from the centres `L y` lie in `G`, the **block rotation** `R_V`
rotates a `𝔤`-valued gauge parameter at each point `L y + x` by the transport to it,
`(R_V ω)(L y + x) = Ad_{V(y, x)} ω(L y + x)` (`blockRotation`), a gauge transformation `Ad_u` of
the gauge parameters (`LieSpace.adL2`) and so a linear isometry.

It fixes the centres, `V(y, y) = 1` (`blockRotation_apply_centre`), and it turns the block average
`Q'(V)` (Core `eq:block-average`) into the plain average of the blocks:
`Q'(1)(R_V ω) = Q'(V) ω` (`blockAvg_oneC_blockRotation`).  So `R_V` maps the kernel of `Q'(V)`
onto that of `Q'(1)`.  The Gram form of the gauge fixing on that kernel,
`|A D_a ω|² = a⁻² Σ_y (Σ_x |ω(L y + x)|² + |B| |ω(L y)|²)`
(`norm_unitGaugeFixingMap_covariantDerivative_sq`), reads only the norms of the values and the
values at the centres, so `R_V` carries it to the Gram form at the trivial field:
`|A_V D_{a,V} ω| = |A_1 D_{a,1} (R_V ω)|`
(`norm_unitGaugeFixingMap_covariantDerivative_blockRotation`).
This is how the Faddeev–Popov determinant of the gauge fixing does not depend on the field.

## Main definitions

* `CoreLean.WilsonLoop.blockEquiv hL`: the partition `(y, x) ↦ L y + x` of `(ℤ/Lm)⁴` into the
  blocks.
* `CoreLean.WilsonLoop.blockTransportGauge hL hT`: the gauge transformation `L y + x ↦ V(y, x)`.
* `CoreLean.WilsonLoop.blockRotation hG hL hT`: the block rotation `R_V = Ad_{V(y, x)}`.

## Main statements

* `blockRotation_apply_centre`: `R_V` fixes the values at the centres.
* `blockTransportGauge_scaleSite_add`: `R_V` commutes with the translations of the block lattice
  which fix `V`.
* `blockAvg_oneC_blockRotation`: `Q'(1)(R_V ω) = Q'(V) ω`.
* `norm_unitGaugeFixingMap_covariantDerivative_blockRotation`: on the kernel of `Q'(V)`, the norm
  of the gauge fixing of the gauge directions at `V` is that at the trivial field after `R_V`.

## References

* Supplement `S-prop:current-terms` (step (b)).
* Core `eq:block-average`, `def:group-mean`(ii), `def:unit-form`(i).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup RelativeAverage BlockPaths LatticePaths

variable {N : ℕ} {L m : ℕ} [NeZero m] [NeZero (L * m)]

/-! ### The partition into blocks -/

/-- **The blocks partition the unit lattice** (Core `def:block-paths`): for odd `L`, the map
`(y, x) ↦ L y + x` from the sites of the block lattice and the points of a block to the sites of
the unit lattice is a bijection (`IsScaling.bijective_ofs_offP`). -/
def blockEquiv (hL : Odd L) : Site m × blockPts L ≃ Site (L * m) :=
  Equiv.ofBijective (fun p ↦ ofs (scaleSite L p.1) (offP (L / 2) p.2)) <| by
    have h : 2 * (L / 2) + 1 = L := Nat.two_mul_div_two_add_one_of_odd hL
    refine IsScaling.bijective_ofs_offP ?_ (by rw [h])
    rw [h]
    exact isScaling_scaleSite L

@[simp]
theorem blockEquiv_apply (hL : Odd L) (p : Site m × blockPts L) :
    blockEquiv hL p = ofs (scaleSite L p.1) (offP (L / 2) p.2) :=
  rfl

/-! ### The block rotation -/

variable {G : GaugeGroup N} (hG : G.LieInput) {V : Config N (L * m)}

/-- **The gauge transformation of the transports of the blocks**: at the point `L y + x` of the
block of `y`, the transport `V(y, x) ∈ G` from the centre (`unitTransport`), where the transports
lie in `G` (`Config.HasBlockTransportsIn`). -/
def blockTransportGauge (hL : Odd L) (hT : V.HasBlockTransportsIn G L univ) :
    Site (L * m) → G.carrier :=
  fun z ↦ ⟨unitTransport L V ((blockEquiv hL).symm z).1 ((blockEquiv hL).symm z).2,
    hT.mem (mem_univ _) _⟩

/-- **The gauge transformation of the transports at the point `x` of the block of `y`** is the
transport `V(y, x)`. -/
@[simp]
theorem blockTransportGauge_blockEquiv (hL : Odd L) (hT : V.HasBlockTransportsIn G L univ)
    (y : Site m) (x : blockPts L) :
    blockTransportGauge hL hT (blockEquiv hL (y, x)) =
      ⟨unitTransport L V y x, hT.mem (mem_univ y) x⟩ := by
  simp only [blockTransportGauge, Equiv.symm_apply_apply]

/-- **The gauge transformation of the transports commutes with the translations of the block
lattice which fix `V`**: if `V` is invariant under the translation by `L s`, then
`u_V(L s + z) = u_V(z)` (`RelativeAverage.trans_translate`).  So the block rotation commutes with
these translations (`LieSpace.isIntertwiningMap_adL2`). -/
theorem blockTransportGauge_scaleSite_add (hL : Odd L) (hT : V.HasBlockTransportsIn G L univ)
    {s : Site m} (hV : StraightExtension.translate V (scaleSite L s) = V) (z : Site (L * m)) :
    blockTransportGauge hL hT (scaleSite L s + z) = blockTransportGauge hL hT z := by
  obtain ⟨⟨y, x⟩, rfl⟩ := (blockEquiv hL).surjective z
  have h : scaleSite L s + blockEquiv hL (y, x) = blockEquiv hL (s + y, x) := by
    simp only [blockEquiv_apply, ofs, scaleSite_add]
    abel
  rw [h, blockTransportGauge_blockEquiv, blockTransportGauge_blockEquiv]
  refine Subtype.ext ?_
  simp only [unitTransport_def, scaleSite_add, add_comm (scaleSite L s)]
  conv_lhs => rw [← hV]
  exact trans_translate V _ _ _ _

/-- **The block rotation `R_V`** (Supplement `S-prop:current-terms`(b)): the gauge transformation
`(R_V ω)(L y + x) = Ad_{V(y, x)} ω(L y + x)` of the `𝔤`-valued gauge parameters of the unit
lattice by the transports of the blocks (`blockTransportGauge`, `LieSpace.adL2`), a linear
isometry. -/
def blockRotation (hL : Odd L) (hT : V.HasBlockTransportsIn G L univ) :
    LieSpace.L2 hG (Site (L * m)) ≃ₗᵢ[ℝ] LieSpace.L2 hG (Site (L * m)) :=
  LieSpace.adL2 hG (blockTransportGauge hL hT)

variable {hG}

/-- **`R_V` commutes with the translations of the block lattice which fix `V`** (Supplement
`S-sec:symbols`, "Cosets"): for translations `g ↦ L φ g` of the unit lattice by sites of the block
lattice, under which `V` is invariant, `R_V` intertwines the translations of the gauge parameters
(`blockTransportGauge_scaleSite_add`, `LieSpace.isIntertwiningMap_adL2`). -/
theorem isIntertwiningMap_blockRotation {H : Type*} [AddCommGroup H] (φ : H →+ Site m)
    (hL : Odd L) (hT : V.HasBlockTransportsIn G L univ)
    (hV : ∀ g, StraightExtension.translate V (scaleSite L (φ g)) = V) :
    (siteTranslationRep ((scaleSiteHom L).comp φ) hG).IsIntertwiningMap
      (siteTranslationRep ((scaleSiteHom L).comp φ) hG)
      (blockRotation hG hL hT).toLinearEquiv.toLinearMap :=
  letI := siteAddAction ((scaleSiteHom L).comp φ)
  LieSpace.isIntertwiningMap_adL2 (MonoidHom.id (Multiplicative H))
    fun (g : Multiplicative H) z ↦
      congrArg (LieSpace.adHom hG) (blockTransportGauge_scaleSite_add hL hT (hV g.toAdd) z)

/-- **The value of `R_V ω` at the point `L y + x`** is `Ad_{V(y, x)} ω(L y + x)`. -/
theorem blockRotation_apply_ofs (hL : Odd L) (hT : V.HasBlockTransportsIn G L univ)
    (ω : LieSpace.L2 hG (Site (L * m))) (y : Site m) (x : blockPts L) :
    (blockRotation hG hL hT ω).ofLp (ofs (scaleSite L y) (offP (L / 2) x)) =
      LieSpace.adIsometry hG (hT.mem (mem_univ y) x)
        (ω.ofLp (ofs (scaleSite L y) (offP (L / 2) x))) := by
  rw [← blockEquiv_apply hL (y, x), blockRotation, LieSpace.ofLp_adL2_apply,
    blockTransportGauge_blockEquiv, LieSpace.adHom_apply]

/-- **`R_V` preserves the norms of the values.** -/
theorem norm_blockRotation_apply (hL : Odd L) (hT : V.HasBlockTransportsIn G L univ)
    (ω : LieSpace.L2 hG (Site (L * m))) (z : Site (L * m)) :
    ‖(blockRotation hG hL hT ω).ofLp z‖ = ‖ω.ofLp z‖ := by
  rw [blockRotation, LieSpace.ofLp_adL2_apply, LinearIsometryEquiv.norm_map]

/-- **`R_V` fixes the values at the centres** of the blocks: the transport `V(y, y)` of the
centre is `1` (`RetainedUnit.trans_center`, whose `[NeZero N]` is inherited). -/
theorem blockRotation_apply_centre [NeZero N] (hL : Odd L) (hT : V.HasBlockTransportsIn G L univ)
    (ω : LieSpace.L2 hG (Site (L * m))) (y : Site m) :
    (blockRotation hG hL hT ω).ofLp (scaleSite L y) = ω.ofLp (scaleSite L y) := by
  have h := blockRotation_apply_ofs hL hT ω y (ctr (L / 2))
  rw [offP_ctr, ofs_zero] at h
  rw [h]
  exact LieSpace.ext (by
    rw [LieSpace.val_adIsometry, unitTransport_def,
      RetainedUnit.trans_center _ _ _ (offP_ctr (L / 2)), Ad_one])

/-- **`R_V` turns the block average `Q'(V)` into that of the trivial field** (Core
`eq:block-average`): `Q'(1)(R_V ω)(L y) = Q'(V) ω (L y)`, both being
`L⁻⁴ Σ_x Ad_{V(y, x)} ω(L y + x)`. -/
theorem blockAvg_oneC_blockRotation (hL : Odd L) (hT : V.HasBlockTransportsIn G L univ)
    (ω : LieSpace.L2 hG (Site (L * m))) (y : Site m) :
    blockAvg oneC (LieSpace.valL2 hG _ (blockRotation hG hL hT ω)) (scaleSite L y) (L / 2) =
      blockAvg V (LieSpace.valL2 hG _ ω) (scaleSite L y) (L / 2) := by
  simp only [blockAvg, trans_oneC, Ad_one, LieSpace.valL2_apply, blockRotation_apply_ofs,
    LieSpace.val_adIsometry, unitTransport_def]

/-- **The Gram form of the gauge fixing on the kernel of the block average, at `V` and after `R_V`
at the trivial field** (Supplement `S-prop:current-terms`(b)): at a field `V` regular on all the
blocks (`Config.IsBlockRegular`), for a gauge parameter `ω` whose block average `Q'(V) ω`
vanishes, `|A_V D_{a,V} ω| = |A_1 D_{a,1} (R_V ω)|`, with `R_V ω` in the kernel of `Q'(1)`
(`blockAvg_oneC_blockRotation`).  Both are
`a⁻¹ (Σ_y (Σ_x |ω(L y + x)|² + |B| |ω(L y)|²))^{1/2}`
(`norm_unitGaugeFixingMap_covariantDerivative_sq`), which `R_V` preserves
(`norm_blockRotation_apply`, `blockRotation_apply_centre`). -/
theorem norm_unitGaugeFixingMap_covariantDerivative_blockRotation [NeZero N] (hL : Odd L)
    (hV : V.IsBlockRegular G L univ) (a : ℝ) (ω : LieSpace.L2 hG (Site (L * m)))
    (hω : ∀ y, blockAvg V (LieSpace.valL2 hG _ ω) (scaleSite L y) (L / 2) = 0) :
    ‖unitGaugeFixingMap hG L V univ (covariantDerivative hG (a : ℂ) V ω)‖ =
      ‖unitGaugeFixingMap hG L oneC univ (covariantDerivative hG (a : ℂ) oneC
        (blockRotation hG hL hV.hasBlockTransportsIn ω))‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_unitGaugeFixingMap_covariantDerivative_sq hG hV a ω fun y _ ↦ hω y,
    norm_unitGaugeFixingMap_covariantDerivative_sq hG Config.isBlockRegular_oneC a _
      fun y _ ↦ by rw [blockAvg_oneC_blockRotation, hω]]
  simp only [norm_blockRotation_apply, blockRotation_apply_centre]

/-- **`Q'(V)` after `R_V⁻¹` is the plain average of the blocks**: `Q'(V)(R_V⁻¹ ω) = Q'(1) ω`
(`blockAvg_oneC_blockRotation`). -/
theorem blockAvg_blockRotation_symm (hL : Odd L) (hT : V.HasBlockTransportsIn G L univ)
    (ω : LieSpace.L2 hG (Site (L * m))) (y : Site m) :
    blockAvg V (LieSpace.valL2 hG _ ((blockRotation hG hL hT).symm ω)) (scaleSite L y) (L / 2) =
      blockAvg oneC (LieSpace.valL2 hG _ ω) (scaleSite L y) (L / 2) := by
  rw [← blockAvg_oneC_blockRotation hL hT, LinearIsometryEquiv.apply_symm_apply]

/-- **The Gram forms of the gauge fixing at two fields regular on the blocks agree after
`R_{V'}⁻¹ R_V`** (Supplement `S-prop:current-terms`(b)): for `ω` in the kernel of `Q'(V)`,
`R_{V'}⁻¹ R_V ω` lies in the kernel of `Q'(V')` and
`|A_V D_{a,V} ω| = |A_{V'} D_{a,V'} (R_{V'}⁻¹ R_V ω)|`: both are the norm at the trivial field
of `R_V ω` (`norm_unitGaugeFixingMap_covariantDerivative_blockRotation`). -/
theorem norm_unitGaugeFixingMap_covariantDerivative_blockRotation_symm [NeZero N] (hL : Odd L)
    {V' : Config N (L * m)} (hV : V.IsBlockRegular G L univ) (hV' : V'.IsBlockRegular G L univ)
    (a : ℝ) (ω : LieSpace.L2 hG (Site (L * m)))
    (hω : ∀ y, blockAvg V (LieSpace.valL2 hG _ ω) (scaleSite L y) (L / 2) = 0) :
    ‖unitGaugeFixingMap hG L V univ (covariantDerivative hG (a : ℂ) V ω)‖ =
      ‖unitGaugeFixingMap hG L V' univ (covariantDerivative hG (a : ℂ) V'
        ((blockRotation hG hL hV'.hasBlockTransportsIn).symm
          (blockRotation hG hL hV.hasBlockTransportsIn ω)))‖ := by
  rw [norm_unitGaugeFixingMap_covariantDerivative_blockRotation hL hV a ω hω,
    norm_unitGaugeFixingMap_covariantDerivative_blockRotation hL hV' a _ fun y ↦ by
      rw [blockAvg_blockRotation_symm, blockAvg_oneC_blockRotation, hω],
    LinearIsometryEquiv.apply_symm_apply]

/-- **The gauge fixing detects the gauge parameters of mean zero on the blocks** (Supplement
`S-prop:current-terms`(b): "`A D_0` is bijective"): at a field `V` regular on all the blocks, for a
gauge parameter `ω` whose block average `Q'(V) ω` vanishes and a spacing `a ≠ 0`,
`A_V D_{a,V} ω = 0` only for `ω = 0`.  The Gram form
`a⁻² Σ_y (Σ_x |ω(L y + x)|² + |B| |ω(L y)|²)` (`norm_unitGaugeFixingMap_covariantDerivative_sq`)
bounds `a⁻² |ω|²`, the blocks partitioning the unit lattice (`blockEquiv`). -/
theorem unitGaugeFixingMap_covariantDerivative_eq_zero_iff [NeZero N] (hL : Odd L)
    (hV : V.IsBlockRegular G L univ) {a : ℝ} (ha : a ≠ 0) {ω : LieSpace.L2 hG (Site (L * m))}
    (hω : ∀ y, blockAvg V (LieSpace.valL2 hG _ ω) (scaleSite L y) (L / 2) = 0) :
    unitGaugeFixingMap hG L V univ (covariantDerivative hG (a : ℂ) V ω) = 0 ↔ ω = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero, map_zero]⟩
  have e := norm_unitGaugeFixingMap_covariantDerivative_sq hG hV a ω fun y _ ↦ hω y
  rw [h, norm_zero, zero_pow two_ne_zero, eq_comm, mul_eq_zero, inv_eq_zero] at e
  have hs := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ by positivity).1
    (e.resolve_left (pow_ne_zero 2 ha))
  refine PiLp.ext fun z ↦ ?_
  obtain ⟨⟨y, x⟩, rfl⟩ := (blockEquiv hL).surjective z
  have hy := hs y (mem_univ y)
  rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at hy
  simpa using (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ by positivity).1 hy.1 x (mem_univ x)

end CoreLean.WilsonLoop
