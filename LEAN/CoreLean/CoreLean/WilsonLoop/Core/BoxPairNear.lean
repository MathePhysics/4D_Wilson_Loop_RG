module

public import CoreLean.WilsonLoop.Core.BoxPairFormNear
public import CoreLean.WilsonLoop.Core.BoxPairHolomorphic
public import CoreLean.WilsonLoop.Core.BoxPairLabel

/-!
# The box at a pair — `prop:box-pair`

For a small and old component `X` of a label and a configuration `𝐔` near a gauge field `U`, with
`M^n(𝐔) = e^{iB'}V` on the bonds of `T^{(n)}` in `X` with no end in `Λ_X`, `V = M^n(U)` and
`‖B'‖_∞ ≤ ε`, `prop:box-pair` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) says that the
four objects `V^r_Λ[𝐔]`, `U^r_0[𝐔]`, `𝔸_0[𝐔]` with `u_0[𝐔]`, and `V_0[𝐔]` of `def:box-pair` are
defined and near their values at the trivial configuration or at `U`, with the bound `ϑ = C₂₄ M⁷ ε`.

The parts (i), (ii) and (iii) are in `BoxPairBackgroundNear`, `BoxPairConfigNear` and
`BoxPairFormNear`.  Here are (iv) and the whole proposition.  A bond of `𝐁_0` of a layer `i < n` has
its blocks within `a_n` of `Z''_n`, so in the last domain of the minimal sequence of `Λ_X`, and the
average of `e^{ia₀𝔸_0[𝐔]}` there carries the factor `a_i/a_n`.  On a bond of the layer `n` the
reference field is the transform of `V^r_Λ[𝐔]` by `u_0[𝐔]`.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.BoxPairProperty`: the conclusion of `prop:box-pair`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsBoxPairConstants`: the numbers `c₁₀`, `c₁₄`, `C₂₄` with
  which it holds.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.bondCells_subset_siteNbhd_reducedRegion`: the blocks of a
  bond of `𝐁_0` of a layer `i < n` lie within `a_n` of `Z''_n`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_boxPairProperty`: **`prop:box-pair`**.

## References

* Core, `prop:box-pair`, `def:box-pair`, `def:box-fluctuation`(iii), `lem:reduced-regions`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup AverageHolo PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Products of factors near `1` -/

omit [NeZero N] in
/-- A gauge transform `u v w⁻¹` of factors within `δ ≤ 1/16` of `1` is within `8δ` of `1`. -/
theorem norm_mul_mul_inv_sub_one_le {u v w : GLN} {δ : ℝ} (hδ : δ ≤ 1 / 16)
    (hu : ‖(u : Mat) - 1‖ ≤ δ) (hv : ‖(v : Mat) - 1‖ ≤ δ) (hw : ‖(w : Mat) - 1‖ ≤ δ) :
    ‖((u * v * w⁻¹ : GLN) : Mat) - 1‖ ≤ 8 * δ := by
  have hδ₀ := (norm_nonneg _).trans hu
  have hw' : ‖((w⁻¹ : GLN) : Mat) - 1‖ ≤ 2 * δ :=
    w.norm_inv_sub_one_le_two_mul hw (by linarith)
  have := List.norm_prod_sub_one_le_pow (l := [(u : Mat), v, ((w⁻¹ : GLN) : Mat)]) (t := 2 * δ) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by linarith, by linarith, hw'⟩)
  refine (le_of_eq (by simp only [List.prod_cons, List.prod_nil, mul_one, Units.val_mul,
    mul_assoc])).trans (this.trans ?_)
  have h₂ : δ * δ ≤ δ / 16 := by nlinarith
  have h₃ : δ * (δ * δ) ≤ δ / 256 := by nlinarith
  calc (1 + 2 * δ) ^ 3 - 1 = 6 * δ + 12 * (δ * δ) + 8 * (δ * (δ * δ)) := by ring
    _ ≤ 8 * δ := by linarith

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The quotient of two gauge transforms** `u v w⁻¹` and `u₀ v₀ w₀⁻¹`, with `v₀` in the gauge
group, the quotient `v v₀⁻¹` and the four transformations within `δ ≤ 1/32` of `1`, is within `32δ`
of `1`: it is `u · v v₀⁻¹ · Ad_{v₀}(w⁻¹ w₀) · u₀⁻¹`. -/
theorem norm_mul_mul_inv_mul_inv_sub_one_le {u v w u₀ v₀ w₀ : GLN} {δ : ℝ} (hδ : δ ≤ 1 / 32)
    (hv₀ : v₀ ∈ G.carrier) (hu : ‖(u : Mat) - 1‖ ≤ δ)
    (hv : ‖((v * v₀⁻¹ : GLN) : Mat) - 1‖ ≤ δ) (hw : ‖(w : Mat) - 1‖ ≤ δ)
    (hu₀ : ‖(u₀ : Mat) - 1‖ ≤ δ) (hw₀ : ‖(w₀ : Mat) - 1‖ ≤ δ) :
    ‖((u * v * w⁻¹ * (u₀ * v₀ * w₀⁻¹)⁻¹ : GLN) : Mat) - 1‖ ≤ 32 * δ := by
  have hδ₀ := (norm_nonneg _).trans hu
  have hu₀' : ‖((u₀⁻¹ : GLN) : Mat) - 1‖ ≤ 4 * δ :=
    (Units.norm_inv_sub_one_le u₀ hu₀ (by linarith)).trans
      ((div_le_iff₀ (by linarith)).2 (by nlinarith))
  have hq : ‖((w⁻¹ * w₀ : GLN) : Mat) - 1‖ ≤ 4 * δ :=
    (Units.norm_inv_mul_sub_one_le (w₀ : Mat) w hw₀ hw (by linarith)).trans
      ((div_le_iff₀ (by linarith)).2 (by nlinarith))
  have hq' : ‖((v₀ * (w⁻¹ * w₀) * v₀⁻¹ : GLN) : Mat) - 1‖ ≤ 4 * δ :=
    (LatticePaths.norm_conj_sub_one' (G.unitary _ hv₀)).trans_le hq
  have := List.norm_prod_sub_one_le_pow (l := [(u : Mat), ((v * v₀⁻¹ : GLN) : Mat),
    ((v₀ * (w⁻¹ * w₀) * v₀⁻¹ : GLN) : Mat), ((u₀⁻¹ : GLN) : Mat)]) (t := 4 * δ) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by linarith, by linarith, hq', hu₀'⟩)
  have e : u * v * w⁻¹ * (u₀ * v₀ * w₀⁻¹)⁻¹ =
      u * ((v * v₀⁻¹) * ((v₀ * (w⁻¹ * w₀) * v₀⁻¹) * u₀⁻¹)) := by group
  have e' : ((u * v * w⁻¹ * (u₀ * v₀ * w₀⁻¹)⁻¹ : GLN) : Mat) =
      [(u : Mat), ((v * v₀⁻¹ : GLN) : Mat), ((v₀ * (w⁻¹ * w₀) * v₀⁻¹ : GLN) : Mat),
        ((u₀⁻¹ : GLN) : Mat)].prod := by
    rw [e, Units.val_mul, Units.val_mul (v * v₀⁻¹), Units.val_mul (v₀ * (w⁻¹ * w₀) * v₀⁻¹)]
    simp only [List.prod_cons, List.prod_nil, mul_one]
  rw [e']
  refine this.trans ?_
  have h₂ : δ * δ ≤ δ / 32 := by nlinarith
  have h₃ : δ * (δ * δ) ≤ δ / 1024 := by nlinarith
  have h₄ : δ * (δ * (δ * δ)) ≤ δ / 32768 := by nlinarith
  calc (1 + 4 * δ) ^ 4 - 1 = 16 * δ + 96 * (δ * δ) + 256 * (δ * (δ * δ)) +
        256 * (δ * (δ * (δ * δ))) := by ring
    _ ≤ 32 * δ := by linarith

namespace Label.IsSmallOld

/-! ### The bonds of `𝐁_0` -/

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The blocks of a bond of `𝐁_0` of a layer `i < n` lie within `a_n` of `Z''_n`** (Core, the
proof of `prop:box-pair`(iv)): the ends of the bond lie in `Z''_n`
(`centre_mem_boxShell_one_of_mem`). -/
theorem bondCells_subset_siteNbhd_reducedRegion {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (hL : 28 ≤ C.L) {i : ℕ} {hi : i ≤ C.k} (hin : i < n) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ hX.boxBonds hL i hi) :
    C.bondCells hi b ⊆ siteNbhd (ℓ.reducedRegion P X n) (C.L ^ n) := by
  have h₀ : P.oldOrder n < n := by
    have := hX.isActive.oldOrder_lt_baseOrder
    have := hX.isActive.baseOrder_add_one_lt
    omega
  have hZ : ℓ.boxShell P X 1 = ℓ.reducedRegion P X n := by
    rw [← boxShell_succ_sub_eq_reducedRegion h₀ le_rfl, Nat.add_sub_cancel_left]
  have hend (w) (hw : w ∈ bondEnds b) : (C.cells i hi).centre w ∈ ℓ.reducedRegion P X n :=
    hZ ▸ hX.centre_mem_boxShell_one_of_mem (R := 1) hL (.inr hb) hin hw
  have hside : ((C.cells i hi).side - 1) / 2 ≤ C.L ^ n := by
    have := Nat.pow_le_pow_right C.L_pos hin.le
    rw [C.cells_side]
    omega
  have hdist (x : Site C.size) :
      Blocks.dinf x ((C.cells i hi).centre ((C.cells i hi).cubeOf x)) ≤ C.L ^ n :=
    (mem_siteBox.1 (CubeGrid.sites_subset_siteBox _ (CubeGrid.mem_sites_cubeOf x))).trans hside
  intro x hx
  rcases Scales.mem_bondCells.1 hx with h | h
  · exact mem_siteNbhd.2 ⟨_, hend _ (Sym2.mem_mk_left _ _), h ▸ hdist x⟩
  · exact mem_siteNbhd.2 ⟨_, hend _ (Sym2.mem_mk_right _ _), h ▸ hdist x⟩

/-- **The conclusion of `prop:box-pair`** (Core) for a small and old component `X` of a label, the
centre `z` of the box at a pair, a configuration `W` (the Core's `M^n(𝐔)`) and the bound `ϑ`. -/
structure BoxPairProperty {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : SignedPerm (Fin 4)) (s : ℝ) (z : BoxPairCentre C n G) (W : Config N (C.cellNum n))
    (ϑ : ℝ) : Prop where
  /-- The objects (i)–(iii) are defined. -/
  isBoxPairDefined : 𝔫.cubeTest.IsBoxPairDefined 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) z W
  /-- (i): `V^r_Λ[𝐔]` is near `V^r_Λ[U]` on the bonds of `T^{(n)}` in `X`. -/
  norm_background_mul_inv_sub_one_le :
    ∀ b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X),
      ‖((ℓ.boxPairBackgroundAt P X 𝔫 R s z W b.1 b.2 *
        (ℓ.boxPairBackgroundAt P X 𝔫 R s z z.outer.toConfig b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ ≤ ϑ
  /-- (i): `V^r_Λ[𝐔]` is near `1` on the bonds with both ends in `Λ_X`. -/
  norm_background_sub_one_le :
    ∀ b ∈ C.bondsWithin n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X),
      ‖(ℓ.boxPairBackgroundAt P X 𝔫 R s z W b.1 b.2 : Mat) - 1‖ ≤ ϑ
  /-- (ii): `U^r_0[𝐔] = (e^{ia₀𝓗}U^r_0)^g` with `𝓗`, `∇𝓗` and `g - 1` small in `Λ_X`, and the
  averages of `U^r_0[𝐔]` near `1`. -/
  config : 𝔫.cubeTest.BoxPairConfigProperty 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) z W ϑ
  /-- (iii): `a_n|𝔸_0[𝐔]| ≤ ϑ` within the distance `a_n` of `Z''_n`. -/
  norm_form_le : ∀ μ, ∀ x ∈ siteNbhd (ℓ.reducedRegion P.toOperationParams X n) (C.L ^ n),
    C.spacing n * ‖𝔫.cubeTest.boxPairForm 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) z W μ x‖ ≤ ϑ
  /-- (iii): `a_n²|∇𝔸_0[𝐔]| ≤ ϑ` within the distance `a_n` of `Z''_n`. -/
  norm_Dfw_form_le : ∀ ν μ, ∀ x ∈ siteNbhd (ℓ.reducedRegion P.toOperationParams X n) (C.L ^ n),
    C.spacing n ^ 2 * ‖Dfw ((C.spacing 0 : ℝ) : ℂ) 1 ν (𝔫.cubeTest.boxPairForm 𝔫.𝔱 n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) s
        (LatticeSymm.ofSignedPerm R) z W μ) x‖ ≤ ϑ
  /-- `u_0[𝐔]` has values in the complexified group. -/
  gauge_mem : ∀ y, 𝔫.cubeTest.boxPairGauge 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) z W y ∈ G.complexified
  /-- (iii): `‖u_0[𝐔](y) - 1‖ ≤ ϑ`. -/
  norm_gauge_sub_one_le : ∀ y, ‖(𝔫.cubeTest.boxPairGauge 𝔫.𝔱 n ℓ.ord_le
    ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) s
      (LatticeSymm.ofSignedPerm R) z W y : Mat) - 1‖ ≤ ϑ
  /-- (iv): `V_0[𝐔]` is defined on the bonds of `𝐁_0`: at those of a layer `i < n` the averages of
  `e^{ia₀𝔸_0[𝐔]}` are. -/
  isAverageDefined : ∀ (i : ℕ) (hi : i ≤ C.k), i < n → ∀ b ∈ hX.boxBonds hL i hi,
    C.IsAverageDefined i hi (moveC 1 (((C.spacing 0 : ℝ) : ℂ) • 𝔫.cubeTest.boxPairForm 𝔫.𝔱 n
      ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) s
        (LatticeSymm.ofSignedPerm R) z W)) b
  /-- (iv): `‖V_0[𝐔](c) - 1‖ ≤ ϑ a_i/a_n` on the bonds of `𝐁_0` of a layer `i < n`. -/
  norm_reference_sub_one_le_of_lt : ∀ (i : ℕ) (hi : i ≤ C.k), i < n → ∀ b ∈ hX.boxBonds hL i hi,
    ‖(𝔫.cubeTest.boxPairReference 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) z W i b.1 b.2 : Mat) -
        1‖ ≤ ϑ * (C.spacing i / C.spacing n)
  /-- (iv): `‖V_0[𝐔](c) - 1‖ ≤ ϑ` on the bonds of `𝐁_0` of the layer `n` with both ends in
  `Λ_X`. -/
  norm_reference_sub_one_le : ∀ b ∈ hX.boxBonds hL n ℓ.ord_le,
    b ∈ C.bondsWithin n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) →
    ‖(𝔫.cubeTest.boxPairReference 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) z W n b.1 b.2 : Mat) -
        1‖ ≤ ϑ
  /-- (iv): `‖V_0[𝐔](c) V_0[U](c)⁻¹ - 1‖ ≤ ϑ` on all the bonds of `𝐁_0`. -/
  norm_reference_mul_inv_sub_one_le : ∀ (i : ℕ) (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi,
    ‖((𝔫.cubeTest.boxPairReference 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) z W i b.1 b.2 *
      (𝔫.cubeTest.boxPairReference 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) z z.outer.toConfig i
          b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ ≤ ϑ

/-- **The proof of `prop:box-pair`(iv)** (Core), and the collection of the parts: if the objects
(i)–(iii) are defined at `W` and the bounds (i)–(iii) hold with `δ ≤ 1/32`, and those of (iii) also
at the outer field itself, then the conclusion of `prop:box-pair` holds with `32δ`. -/
theorem boxPairProperty_of_near {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s : ℝ} {z : BoxPairCentre C n G} {B₃ : ℝ}
    (hz : ℓ.IsBoxPairCentreAt P X 𝔫 R s z B₃) {W : Config N (C.cellNum n)}
    (hdef : 𝔫.cubeTest.IsBoxPairDefined 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) z W)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 32)
    (h₁ : ∀ b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X),
      ‖((ℓ.boxPairBackgroundAt P X 𝔫 R s z W b.1 b.2 *
        (ℓ.boxPairBackgroundAt P X 𝔫 R s z z.outer.toConfig b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ ≤ δ)
    (h₂ : ∀ b ∈ C.bondsWithin n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X),
      ‖(ℓ.boxPairBackgroundAt P X 𝔫 R s z W b.1 b.2 : Mat) - 1‖ ≤ δ)
    (hc : 𝔫.cubeTest.BoxPairConfigProperty 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) z W δ)
    (hf : 𝔫.cubeTest.BoxPairFormProperty 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) z W δ)
    (hf₀ : 𝔫.cubeTest.BoxPairFormProperty 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) z z.outer.toConfig δ) :
    hX.BoxPairProperty hL 𝔫 R s z W (32 * δ) := by
  have hle : δ ≤ 32 * δ := by linarith
  have hΩ := 𝔫.cubeTest.siteNbhd_subset_freeSeq_Ω_of_distGE (hn := ℓ.ord_le)
    hX.distGE_reducedRegion_self hL hz.eMc_le hz.M₁_le
  have hcells {i : ℕ} {hi : i ≤ C.k} (hin : i < n) {b} (hb : b ∈ hX.boxBonds hL i hi) :=
    (hX.bondCells_subset_siteNbhd_reducedRegion hL hin hb).trans hΩ
  have hn₀ := C.spacing_pos n
  have href {i : ℕ} (hi : i ≤ C.k) (hin : i < n) (W') (b : Fin 4 × Site (C.cellNum i)) :
      𝔫.cubeTest.boxPairReference 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) z W' i b.1 b.2 =
      C.complexAverage i hi (moveC 1 (((C.spacing 0 : ℝ) : ℂ) • 𝔫.cubeTest.boxPairForm 𝔫.𝔱 n
        ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) s
          (LatticeSymm.ofSignedPerm R) z W')) b.1 b.2 := by
    rw [CubeTestParams.boxPairReference, Function.update_of_ne hin.ne,
      Scales.complexAverages_of_le _ hi]
  have hrefn (W') (b : Fin 4 × Site (C.cellNum n)) :
      𝔫.cubeTest.boxPairReference 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) z W' n b.1 b.2 =
      𝔫.cubeTest.boxPairGauge 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) z W' b.2 *
        ℓ.boxPairBackgroundAt P X 𝔫 R s z W' b.1 b.2 *
        (𝔫.cubeTest.boxPairGauge 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) z W'
            (b.2 + unit _ b.1))⁻¹ := by
    rw [CubeTestParams.boxPairReference, Function.update_self, GaugeTransform.smul_apply]
  refine
    { isBoxPairDefined := hdef
      norm_background_mul_inv_sub_one_le := fun b hb ↦ (h₁ b hb).trans hle
      norm_background_sub_one_le := fun b hb ↦ (h₂ b hb).trans hle
      config := hc.mono hle
      norm_form_le := fun μ x hx ↦ (hf.norm_le μ x (hΩ hx)).trans hle
      norm_Dfw_form_le := fun ν μ x hx ↦ (hf.norm_Dfw_le ν μ x (hΩ hx)).trans hle
      gauge_mem := hf.gauge_mem
      norm_gauge_sub_one_le := fun y ↦ (hf.norm_gauge_sub_one_le y).trans hle
      isAverageDefined := fun i hi hin b hb ↦ (hf.average i hi hin.le b (hcells hin hb)).1
      norm_reference_sub_one_le_of_lt := fun i hi hin b hb ↦ ?_
      norm_reference_sub_one_le := fun b _ hb ↦ ?_
      norm_reference_mul_inv_sub_one_le := fun i hi b hb ↦ ?_ }
  · have hi₀ := C.spacing_pos i
    rw [href hi hin]
    exact (hf.average i hi hin.le b (hcells hin hb)).2.trans (by gcongr)
  · rw [hrefn]
    exact (norm_mul_mul_inv_sub_one_le (by linarith) (hf.norm_gauge_sub_one_le _) (h₂ b hb)
      (hf.norm_gauge_sub_one_le _)).trans (by linarith)
  · obtain ⟨hin, hbX⟩ := hX.le_and_mem_bondsWithin_of_mem (R := R) hL (.inr hb)
    obtain rfl | hin := hin.eq_or_lt
    · rw [hrefn, hrefn]
      refine norm_mul_mul_inv_mul_inv_sub_one_le (G := G) hδ ?_ (hf.norm_gauge_sub_one_le _)
        (h₁ b hbX) (hf.norm_gauge_sub_one_le _) (hf₀.norm_gauge_sub_one_le _)
          (hf₀.norm_gauge_sub_one_le _)
      rw [boxPairBackgroundAt, hz.boxPairBackground_eq]
      exact Subtype.prop _
    · have hi₀ := C.spacing_pos i
      have hq : δ * (C.spacing i / C.spacing n) ≤ δ :=
        mul_le_of_le_one_right hδ₀ ((div_le_one hn₀).2 (C.spacing_monotone hin.le))
      rw [href hi hin, href hi hin]
      refine (Units.norm_mul_inv_sub_one_le _ _
        ((hf.average i hi hin.le b (hcells hin hb)).2.trans hq)
          ((hf₀.average i hi hin.le b (hcells hin hb)).2.trans hq) (by linarith)).trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith

end Label.IsSmallOld

/-- **The numbers `c₁₀`, `c₁₄`, `C₂₄` of `prop:box-pair`** (Core), at the numbers `K` of
`thm:minimiser` and `Kd` of `lem:support-moved-minimiser`, the block size `M_c = L^{eMc}` of the
minimal sequences and the numbers `c₉`, `B₈` of `prop:free-data`: for a small and old component `X`
of a label, `ε > 0` with `eq:box-general-smallness` at `c₁₀` and `C₂₄ M⁷ ε ≤ c₁₄`, a gauge field `V`
whose plaquettes in `X` are at most `ε`, and a configuration `W` (the Core's `M^n(𝐔)`) which is
`e^{iB'}V` on the bonds of `T^{(n)}` in `X` with no end in `Λ_X`, with values of `B'` in `𝔤^c` and
`‖B'‖_∞ ≤ ε` (`GaugeGroup.IsMoveOn`), the four objects of the box at a pair are defined and have the
bounds (i)–(iv) with `ϑ = C₂₄ M⁷ ε` (`Label.IsSmallOld.BoxPairProperty`). -/
def MinimiserConstants.IsBoxPairConstants {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (hr : G.IsLogRadius r) (hG : G.LieInput) (Kd : BackgroundFieldNumbers) (eMc : ℕ)
    (c₉ B₈ c₁₀ c₁₄ C₂₄ : ℝ) : Prop :=
  ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
  𝔫.UsesMinimiserConstants K hr hG eMc → eMc ≤ C.eM₂ →
  ∀ t : RetainedGauge.TransportRule, 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG t →
  ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (hX : ℓ.IsSmallOld P.toOperationParams X),
  ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀ → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀ →
  C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄ → ∀ V : GField G (C.cellNum n),
  C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
  ∀ (R : SignedPerm (Fin 4)) (W : Config N (C.cellNum n)), G.IsMoveOn (C.outerBonds n ℓ.ord_le
    ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X)) V.toConfig ε W →
  hX.BoxPairProperty hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
    (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) W
      (C₂₄ * (C.M : ℝ) ^ 7 * ε)

/-- **`prop:box-pair`** (Core, the box at a pair): let `K` be numbers of `thm:minimiser` at which
its conclusion holds, `Kd` numbers at which `lem:support-moved-minimiser` holds
(`HasSupportMovedMinimiser`), `M_c ≥ L R₂ M₁`, `c₉`, `B₈` numbers of
`prop:free-data`, and `c₁₀`, `C₁₄` numbers of `prop:box-general`(i). There are `0 < c₁₀' ≤ c₁₀`,
`c₁₄ > 0` and `C₂₄ ≥ 1` with the conclusion of the proposition
(`MinimiserConstants.IsBoxPairConstants`).

* The transports are `ax` or `m`; the Core has `m`.
* The Core asks `eq:box-general-smallness` with `c₁₀`. The smaller `c₁₀'`, which depends on `L` and
  `G` only, is needed since the smallness conditions of `prop:free-data`, which bound `M^{16} ε` and
  `M⁵ R_n ε`, are used at `2ε`, the radius of the polydisc of the rows `B(B')`, and `c₁₄` bounds
  `M⁷ ε` only. The theorems on `prop:box-general`(iii) and on the centre of the box, which are used
  here, have a smaller `c₁₀` too. -/
theorem HasSupportMovedMinimiser.exists_boxPairProperty {r : ℝ} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {L : ℕ} (hL28 : 28 ≤ L) {K : MinimiserConstants G r L}
    (hK : K.IsMinimalOrbit hr hG) {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hr hG Kd) {eMc : ℕ} (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    {c₉ B₈ c₁₀ C₁₄ : ℝ} (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) :
    ∃ c₁₀' c₁₄ C₂₄ : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 0 < c₁₄ ∧ 1 ≤ C₂₄ ∧
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ := by
  obtain ⟨c, C', hcle, -, hb', hl⟩ := hS.exists_isBoxLandauConstants hL28 hK hMc hc.one_le hb
  obtain ⟨a₀, ha₀, ha₀', H₀⟩ := hS.exists_isBoxPairCentreAt hL28 hK hMc hc hb'
  obtain ⟨a₁, b₁, D₁, ha₁, -, hb₁, hD₁, H₁⟩ := hb'.exists_boxPairBackground_near hc
  obtain ⟨a₂, b₂, D₂, ha₂, -, hb₂, hD₂, H₂⟩ := hl.exists_boxPairConfig_near hMc hb' hc
  obtain ⟨a₃, b₃, D₃, ha₃, -, hb₃, hD₃, H₃⟩ := hl.exists_boxPairForm_near hMc hb' hc
  refine ⟨min (min a₀ a₁) (min a₂ a₃), min (min b₁ b₂) (min b₃ 1), 32 * (D₁ + D₂ + D₃),
    by positivity, (min_le_left _ _).trans ((min_le_left _ _).trans (ha₀'.trans hcle)),
    by positivity, by linarith, ?_⟩
  intro C hL 𝔫 h𝔫 hM₂ t ht n ℓ P X hX ε hε h16 h5 hsm V hV R W hW
  -- one pair of numbers for all the parts
  have hle₀ : min (min a₀ a₁) (min a₂ a₃) ≤ a₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hle₁ : min (min a₀ a₁) (min a₂ a₃) ≤ a₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hle₂ : min (min a₀ a₁) (min a₂ a₃) ≤ a₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hle₃ : min (min a₀ a₁) (min a₂ a₃) ≤ a₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hx₀ : 0 ≤ (C.M : ℝ) ^ 7 * ε := by positivity
  have hsum : 32 * (D₁ + D₂ + D₃) * (C.M : ℝ) ^ 7 * ε =
      32 * ((D₁ + D₂ + D₃) * ((C.M : ℝ) ^ 7 * ε)) := by ring
  have hδ (D : ℝ) (hD : D ≤ D₁ + D₂ + D₃) :
      D * (C.M : ℝ) ^ 7 * ε ≤ (D₁ + D₂ + D₃) * ((C.M : ℝ) ^ 7 * ε) :=
    (mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_right hD hx₀)
  have hd₁ := hδ D₁ (by linarith)
  have hd₂ := hδ D₂ (by linarith)
  have hd₃ := hδ D₃ (by linarith)
  have hδ₀ : 0 ≤ (D₁ + D₂ + D₃) * ((C.M : ℝ) ^ 7 * ε) := by positivity
  rw [hsum] at hsm ⊢
  simp only [le_min_iff] at hsm
  obtain ⟨⟨hs₁, hs₂⟩, hs₃, hs₄⟩ := hsm
  have hz := (H₀ C 𝔫 h𝔫 hM₂ t ht n ℓ P X hX ε hε (h16.trans (by linarith))
    (h5.trans (by linarith)) V hV R).1
  obtain ⟨hB, hB'⟩ := H₁ C 𝔫 h𝔫 hM₂ n ℓ P X hX ε hε (h16.trans (by linarith))
    (h5.trans (by linarith)) (by linarith) V hV R (Kd.trivialRadius K.a₁v) Kd.B₆ W hW
  have hconf := H₂ C 𝔫 h𝔫 hM₂ t ht n ℓ P X hX ε hε (h16.trans (by linarith))
    (h5.trans (by linarith)) (by linarith) V hV R hz W hW
  -- (iii) at `W` and at the outer field itself
  have hform := H₃ C 𝔫 h𝔫 hM₂ t ht n ℓ P X hX ε hε (h16.trans (by linarith))
    (h5.trans (by linarith)) (by linarith) V hV R hz
  obtain ⟨hdef, hf⟩ := hform W hW
  obtain ⟨-, hf₀⟩ := hform V.toConfig (.self hG hε.le)
  exact hX.boxPairProperty_of_near hL hz hdef hδ₀ (by linarith) (fun b hb ↦ (hB b hb).trans hd₁)
    (fun b hb ↦ (hB' b hb).trans hd₁) (hconf.mono hd₂) (hf.mono hd₃) (hf₀.mono hd₃)

end CoreLean.WilsonLoop
