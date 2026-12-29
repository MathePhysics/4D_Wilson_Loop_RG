module

public import CoreLean.WilsonLoop.Core.BondDeviationNorm
public import CoreLean.WilsonLoop.Core.BoxBackgroundExtension
public import CoreLean.WilsonLoop.Core.BoxBackgroundFamily
public import CoreLean.WilsonLoop.Core.BoxEntryGauge
public import CoreLean.WilsonLoop.Core.BoxTests
public import CoreLean.WilsonLoop.Core.BoxWeightSupport
public import CoreLean.WilsonLoop.Core.FreeDataOrbit
public import CoreLean.WilsonLoop.Core.RComponent

/-!
# The cut-offs of the weight in a component of the first class

Core (`BALABAN_CORE.tex`), `lem:box-cutoffs`: at a field with small plaquettes around the box `Λ_X` which equals `1` on the gauge tree `G_r`, the cut-offs of the weight of the box equal one, because the field is close to the background `V^r_Λ`.

* `GField.hsDist_le_of_eq_one_on_gaugeTree`: two gauge fields which agree outside a box, equal `1` on its gauge tree and have small plaquettes at the box are close on every bond with an end in the box.
* `CubeTestParams.BoxBackgroundProperty.hs_sub_one_le`, `.norm_bondLog_le`: the two bounds of `eq:box-cutoffs`.
* `CubeTestParams.BoxBackgroundProperty.boxWeightCutoff_eq_one`: every cut-off of `eq:box-weight` equals one.
* `Label.IsSmallOld.plaqDev_le_of_componentTest_ne_zero`: where `χ_n(X^{∼-6})` does not vanish, the plaquettes at the box are small.

The proof is that of the Core: the gauge of `lem:box-gauges`(ii) makes the first field close to the second, and it is close to `1`, since its values at the ends of a bond of the tree are close.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup Cubes

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **Two fields which equal `1` on the gauge tree of a box are close** (Core, the proof of `lem:box-cutoffs`): let `V` and `V'` agree on the bonds with no end in a box with at most `ℓ` points on a side, let both equal `1` on its gauge tree `G_r`,
and let their plaquettes with a corner in the box be at most `ε`. Then `|V(b) V'(b)⁻¹ - 1| ≤ 44 ℓ³ ε` on every bond `b` with an end in the box. -/
theorem GField.hsDist_le_of_eq_one_on_gaugeTree {m : ℕ} [NeZero m] (h : LatticeSymm m) {V V' : GField G m} {x₀ : Site m} {ℓv : Fin 4 → ℕ} {ℓ : ℕ} (hℓm : ∀ μ, ℓv μ < m) (hℓ : ∀ μ, ℓv μ ≤ ℓ) {ε : ℝ}
    (hoff : ∀ μ x, x ∉ box x₀ ℓv → x + unit m μ ∉ box x₀ ℓv → V μ x = V' μ x)
    (hp : ∀ p : Site m × Fin 4 × Fin 4, p.2.1 < p.2.2 → (∃ y ∈ plaqCorners p.1 p.2.1 p.2.2, y ∈ box x₀ ℓv) → (plaqDev V p : ℝ) ≤ ε ∧ (plaqDev V' p : ℝ) ≤ ε)
    (hV : ∀ b ∈ gaugeTree h (box x₀ ℓv), V b.1 b.2 = 1) (hV' : ∀ b ∈ gaugeTree h (box x₀ ℓv), V' b.1 b.2 = 1)
    {b : Fin 4 × Site m} (hb : b.2 ∈ box x₀ ℓv ∨ b.2 + unit m b.1 ∈ box x₀ ℓv) : hsDist (V b.1 b.2) (V' b.1 b.2) ≤ 44 * (ℓ : ℝ) ^ 3 * ε := by
  obtain ⟨u, ⟨hu, hen⟩, -⟩ := GField.existsUnique_gauge_eq_on_boxEntry (ν := 0) V V' x₀ (hℓm 0)
  set δ := 4 * (ℓ : ℝ) ^ 2 * ε with hδ
  -- the gauge of the box
  have hent : ∀ c : Fin 4 × Site m, c.2 ∈ box x₀ ℓv ∨ c.2 + unit m c.1 ∈ box x₀ ℓv → hsDist (V.gauge u c.1 c.2) (V' c.1 c.2) ≤ δ := fun c hc ↦
    GField.hsDist_gauge_le_four_mul_sq_of_boxEntry hℓm (fun μ ↦ by exact_mod_cast hℓ μ) hoff (fun x μ hμ hx ↦ hp (x, 0, μ) hμ hx) hu hen hc
  have hδ₀ : 0 ≤ δ := (hsDist_nonneg _ _).trans (hent b hb)
  -- along a bond of the tree the gauge changes little
  let F := gaugeTreeForest h x₀ hℓm
  have hstep : ∀ x ∈ box x₀ ℓv, hsDist (u x) (u (F.parent x)) ≤ δ := fun x hx ↦ by
    have hmem := F.parentEdge_mem x hx
    have hends := F.ends_parentEdge x hx
    set c := F.parentEdge x
    have hcV : V.gauge u c.1 c.2 = u c.2 * (u (c.2 + unit m c.1))⁻¹ := by rw [GField.gauge, hV c hmem, mul_one]
    have hd : hsDist (u c.2) (u (c.2 + unit m c.1)) ≤ δ := by
      have hxc : c.2 ∈ box x₀ ℓv ∨ c.2 + unit m c.1 ∈ box x₀ ℓv := by
        rcases mem_bondEnds.1 (hends ▸ Sym2.mem_mk_right (F.parent x) x : x ∈ bondEnds c) with h' | h'
        · exact Or.inl (h' ▸ hx)
        · exact Or.inr (h' ▸ hx)
      have := hent c hxc
      rwa [hcV, hV' c hmem, hsDist_one_right] at this
    rcases Sym2.eq_iff.1 hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [← h₁, ← h₂, hsDist_comm]; exact hd
    · rw [← h₂, ← h₁]; exact hd
  have hheight : ∀ k : ℕ, ∀ x ∈ box x₀ ℓv, F.height x < k → hsDist (u x) 1 ≤ k * δ := by
    intro k
    induction k with
    | zero => exact fun x _ hx ↦ absurd hx (Nat.not_lt_zero _)
    | succ k ih =>
      intro x hx hk
      have hpar : hsDist (u (F.parent x)) 1 ≤ k * δ := by
        by_cases hy : F.parent x ∈ box x₀ ℓv
        · exact ih _ hy ((F.height_lt x hx hy).trans_le (Nat.lt_succ_iff.1 hk))
        · rw [hu _ hy, hsDist_self]; positivity
      have := hsDist_triangle (u x) (u (F.parent x)) 1
      push_cast
      linarith only [this, hpar, hstep x hx]
  have hu₁ : ∀ x, hsDist (u x) 1 ≤ 4 * ℓ * δ := fun x ↦ by
    by_cases hx : x ∈ box x₀ ℓv
    · exact_mod_cast hheight (4 * ℓ) x hx (gaugeTreeForestOfEqBox_height_lt h hℓm rfl hℓ hx)
    · rw [hu x hx, hsDist_self]; positivity
  -- the two bounds together
  have h₁ : hsDist (V b.1 b.2) (V.gauge u b.1 b.2) ≤ 8 * ℓ * δ := by
    have h2 := hsDist_mul_mul_le (1 * V b.1 b.2) 1 (u b.2 * V b.1 b.2) (u (b.2 + unit m b.1))⁻¹
    rw [hsDist_mul_right, one_mul, mul_one, hsDist_comm 1 (u b.2), ← inv_one, hsDist_inv_inv, inv_one, hsDist_comm 1 (u _)] at h2
    rw [GField.gauge]
    linarith only [h2, hu₁ b.2, hu₁ (b.2 + unit m b.1)]
  have hℓ₁ : (1 : ℝ) ≤ ℓ := by
    have : 0 < ℓv 0 := by rcases hb with h' | h' <;> exact (Nat.zero_le _).trans_lt (mem_box_iff_val.1 h' 0)
    exact_mod_cast this.trans_le (hℓ 0)
  have h₂ : δ ≤ ℓ * δ := le_mul_of_one_le_left hδ₀ hℓ₁
  have h₃ := hsDist_triangle (V b.1 b.2) (V.gauge u b.1 b.2) (V' b.1 b.2)
  have h₄ : 44 * (ℓ : ℝ) ^ 3 * ε = 11 * (ℓ * δ) := by rw [hδ]; ring
  have h₅ : 0 ≤ ℓ * δ := by positivity
  rw [h₄]
  linarith only [h₁, h₂, h₃, h₅, hent b hb]

/-! ### The background of a box -/

namespace CubeTestParams.BoxBackgroundProperty

variable [NeZero N] [CompactSpace G.carrier] {C : CubeSystem} {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)} {s : ℝ} {V : GField G (C.cellNum n)} {ε εb α : ℝ}

/-- **The first bound of `eq:box-cutoffs`** (Core, `lem:box-cutoffs`): let the background of the box have the bounds of `prop:box-background`(i), with the plaquettes at most `ε`, and let the field `V` equal `1` on the gauge tree `G_r`
and have plaquettes with a corner in `Λ` of at most `ε`. Then `|V(b) V^r_Λ(b)⁻¹ - 1| ≤ 44 ℓ³ ε`, `ℓ = 100 M`, on the bonds `b` with an end in `Λ`. -/
theorem hs_sub_one_le (H : P.BoxBackgroundProperty 𝔱 n hn Z Λ s V ε εb α) (hΛ : C.IsFreeDataRegion n hn Z Λ) (O : SignedPerm (Fin 4))
    (hV : ∀ b ∈ gaugeTree (LatticeSymm.ofSignedPerm O) ((C.cells n hn).pointsIn Λ), V b.1 b.2 = 1)
    (hp : ∀ p : Site (C.cellNum n) × Fin 4 × Fin 4, p.2.1 < p.2.2 → (∃ y ∈ plaqCorners p.1 p.2.1 p.2.2, y ∈ (C.cells n hn).pointsIn Λ) → (plaqDev V p : ℝ) ≤ ε)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ C.bondsMeeting n hn Λ) :
    hs ((((V b.1 b.2 * (P.boxBackground 𝔱 n hn Z Λ s (LatticeSymm.ofSignedPerm O) V b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1) ≤ 44 * (100 * C.M : ℝ) ^ 3 * ε := by
  obtain ⟨x₀, ℓv, hℓm, hℓ, hbox⟩ := hΛ.exists_pointsIn_eq_box_le
  have hmem : ∀ c : Fin 4 × Site (C.cellNum n), c ∈ C.bondsMeeting n hn Λ ↔ c.2 ∈ box x₀ ℓv ∨ c.2 + unit _ c.1 ∈ box x₀ ℓv := fun c ↦ by
    rw [← hbox]
    exact Scales.mem_bondsMeeting.trans (or_congr CubeGrid.mem_pointsIn.symm CubeGrid.mem_pointsIn.symm)
  have h1 := H.eq_one O.perm fun μ ↦ decide (O.sign μ = 1)
  have h2 := H.plaqSmallOn O.perm fun μ ↦ decide (O.sign μ = 1)
  rw [hbox] at h1 hV hp
  have key := GField.hsDist_le_of_eq_one_on_gaugeTree (LatticeSymm.ofSignedPerm O) (V := V) (V' := P.boxBackground 𝔱 n hn Z Λ s (LatticeSymm.ofSignedPerm O) V) hℓm hℓ (ε := ε)
    (fun μ x hx hx' ↦ (boxBackground_mem_extensions (μ, x) fun hb' ↦ ((hmem _).1 hb').elim hx hx').symm)
    (fun p hμν hc ↦ ⟨hp p hμν hc, h2 p (hc.elim fun y hy ↦ hΛ.plaquette_mem_of_corner_mem hμν hy.1 (hbox ▸ hy.2))⟩) hV h1
    ((hmem b).1 hb)
  exact_mod_cast key

variable {r : ℝ}

/-- **The second bound of `eq:box-cutoffs`** (Core, `lem:box-cutoffs`): if moreover `44 √N ℓ³ ε ≤ r_G`, then `‖(1/i) log(V(b) V^r_Λ(b)⁻¹)‖ ≤ 88 √N ℓ³ ε`. -/
theorem norm_bondLog_le (H : P.BoxBackgroundProperty 𝔱 n hn Z Λ s V ε εb α) (hr : G.IsLogRadius r) (hΛ : C.IsFreeDataRegion n hn Z Λ) (hsmall : 44 * Real.sqrt N * (100 * C.M : ℝ) ^ 3 * ε ≤ r) (O : SignedPerm (Fin 4))
    (hV : ∀ b ∈ gaugeTree (LatticeSymm.ofSignedPerm O) ((C.cells n hn).pointsIn Λ), V b.1 b.2 = 1)
    (hp : ∀ p : Site (C.cellNum n) × Fin 4 × Fin 4, p.2.1 < p.2.2 → (∃ y ∈ plaqCorners p.1 p.2.1 p.2.2, y ∈ (C.cells n hn).pointsIn Λ) → (plaqDev V p : ℝ) ≤ ε)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ C.bondsMeeting n hn Λ) :
    ‖bondLog V (P.boxBackground 𝔱 n hn Z Λ s (LatticeSymm.ofSignedPerm O) V) b‖ ≤ 88 * Real.sqrt N * (100 * C.M : ℝ) ^ 3 * ε := by
  have h1 := mul_le_mul_of_nonneg_left (H.hs_sub_one_le hΛ O hV hp hb) (Real.sqrt_nonneg N)
  have h2 := (opNorm_le_sqrt_mul_hs _).trans h1
  have h3 := hr.norm_smul_logM_le (V b.1 b.2 * (P.boxBackground 𝔱 n hn Z Λ s (LatticeSymm.ofSignedPerm O) V b.1 b.2)⁻¹ : G.carrier).2 (h2.trans (by linarith only [hsmall]))
  rw [norm_bondLog_eq_norm_logM, ← norm_smul_logM]
  have h4 := mul_le_mul (by linarith only [Real.pi_le_four] : Real.pi / 2 ≤ 2) h2 (norm_nonneg _) zero_le_two
  linarith only [h3, h4]

/-- **The weight of the box is defined at such a field, up to `U_{n,Z}(V)`, and every cut-off of `eq:box-weight` equals one** (Core, `lem:box-cutoffs`), if the scale `c` of the cut-offs, the Core's `M₀ ε_n`, is at least `88 √N ℓ³ ε`. -/
theorem boxWeightCutoff_eq_one (H : P.BoxBackgroundProperty 𝔱 n hn Z Λ s V ε εb α) (hr : G.IsLogRadius r) (hΛ : C.IsFreeDataRegion n hn Z Λ) (hsmall : 44 * Real.sqrt N * (100 * C.M : ℝ) ^ 3 * ε ≤ r) (O : SignedPerm (Fin 4))
    (hV : ∀ b ∈ gaugeTree (LatticeSymm.ofSignedPerm O) ((C.cells n hn).pointsIn Λ), V b.1 b.2 = 1)
    (hp : ∀ p : Site (C.cellNum n) × Fin 4 × Fin 4, p.2.1 < p.2.2 → (∃ y ∈ plaqCorners p.1 p.2.1 p.2.2, y ∈ (C.cells n hn).pointsIn Λ) → (plaqDev V p : ℝ) ≤ ε)
    {κ c : ℝ} (hκ : 0 < κ) (hc₀ : 0 < c) (hc : 88 * Real.sqrt N * (100 * C.M : ℝ) ^ 3 * ε ≤ c) :
    P.boxWeightCutoff 𝔱 n hn Z Λ s (LatticeSymm.ofSignedPerm O) κ c V = 1 ∧ ∀ b ∈ C.bondsMeeting n hn Λ, bondDeviation V (P.boxBackground 𝔱 n hn Z Λ s (LatticeSymm.ofSignedPerm O) V) b < 1 := by
  refine ⟨prod_eq_one fun b hb ↦ softChiReal_eq_one hκ ((div_le_one hc₀).2 ((H.norm_bondLog_le hr hΛ hsmall O hV hp hb).trans hc)), fun b hb ↦ ?_⟩
  have h2 := (opNorm_le_sqrt_mul_hs _).trans (mul_le_mul_of_nonneg_left (H.hs_sub_one_le hΛ O hV hp hb) (Real.sqrt_nonneg N))
  rw [bondDeviation_eq_ofReal, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (h2.trans_lt (lt_of_le_of_lt (by linarith only [hsmall]) hr.lt_one))

end CubeTestParams.BoxBackgroundProperty

/-! ### The tests of a component of the first class -/

namespace Label.IsSmallOld

variable [NeZero N] [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {Q : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The plaquettes at the box where `χ_n(X^{∼-6})` does not vanish** (Core, the last sentence of `lem:box-cutoffs`): the box `Λ_X` lies in `X^{∼-6}`, so that the plaquettes of `V_n` with a corner in `Λ_X` are at most `2(1 + κ_s) ε_n`. -/
theorem plaqDev_le_of_componentTest_ne_zero (hX : ℓ.IsSmallOld Q X) (H : HistoryTests C G) (hP : H.cubeTest.ParameterBounds) (hR : 7 ≤ C.R n) (hκ : 0 < H.κs) (hε : H.ε n ≠ 0) (hε' : H.ε n ≠ ⊤) {V : GField G (C.cellNum n)}
    (ht : ℓ.componentTest X H V ≠ 0) {p : Site (C.cellNum n) × Fin 4 × Fin 4} (hp : p.2.1 < p.2.2) (hc : ∃ y ∈ plaqCorners p.1 p.2.1 p.2.2, y ∈ (C.cells n ℓ.ord_le).pointsIn (ℓ.treatedBox Q X)) :
    (plaqDev V p : ℝ) ≤ 2 * ((1 + H.κs) * (H.ε n).toReal) := by
  obtain ⟨y, hy, hyΛ⟩ := hc
  have hz : (C.cells n ℓ.ord_le).centre y ∈ DomainSeq.plaqCornerSites n ℓ.ord_le p := CubeGrid.mem_pointsIn.1 (Scales.plaqCorners_subset_pointsIn_iff.2 (Subset.refl _) hy)
  have hcore : (C.cells n ℓ.ord_le).centre y ∈ ℓ.componentCore X := by
    rw [componentCore, hX.shrinkSites_eq_oldNbhd]
    exact oldNbhd_mono (Nat.zero_le 4) (hX.treatedBox_subset_oldNbhd (CubeGrid.mem_pointsIn.1 hyΛ))
  rw [componentTest, HistoryTests.regionTest, ite_eq_right (by have := hX.one_le; omega)] at ht
  exact CubeTestParams.plaqDev_le_of_testProduct_ne_zero hP.M₁_le hP.eMc_le_eM₂ hR hκ hε hε' (.inr ⟨hP.a₀v_nonneg, hP.a₀v_le⟩) ht
    (CubeGrid.mem_inner.2 (((C.r n ℓ.ord_le).isUnion_shrinkSites _ 6).of_dvd (C.s_side_dvd_r ℓ.ord_le) _ hcore)) (C.plaqCornerSites_subset_cubeSupport_cubeOf hp.ne hz)

end Label.IsSmallOld

end CoreLean.WilsonLoop

end
