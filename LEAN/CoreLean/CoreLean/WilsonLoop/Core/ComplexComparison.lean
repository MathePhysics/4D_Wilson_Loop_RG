module

public import CoreLean.WilsonLoop.Core.ComplexAxialMinimiser
public import CoreLean.WilsonLoop.Core.HolomorphicFamily
public import CoreLean.WilsonLoop.Core.LayerGain
public import CoreLean.WilsonLoop.GaugeGroup.UnitaryLogarithm

/-!
# The comparison of two minimisers at complex data — `prop:comparison`(ii), (iii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) states `prop:comparison` for functions `B` with
values in `𝔤^c`: the configurations `(e^{ia₀𝓗'(B)}U)^{w(B)}` are holomorphic in `B`, and at real `B`
they are the minimal configurations of the data `e^{iB}V'₀`.  `Core/ComparisonMove.lean` reads the
real part in our sequences of domains.  This file reads the complex part: at complex data
`e^{iB}V'₀` the minimiser `U^{ax}` of `def:chain-pair`(ii) (`DomainSeq.complexAxialMinimiser`),
formed at any centre `𝖣^r`, is the moved configuration of the comparison, and the bound
`eq:comparison` holds for rows which grow with the distance.

The first statement is the identity theorem: a function which is holomorphic in the rows and which
is, at the real rows, the minimiser in the axial gauge of the real data, is `U^{ax}` at the complex
rows (the remark after `def:chain-pair`: "in general it is the continuation of this configuration as
a holomorphic function of the data").

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.RowGrowthLE D b δ β y`: seen from the site `y`, the rows `b` on the
  bonds of the layers are at most `β e^{δ d(y, c'_-)}`.
* `CoreLean.WilsonLoop.IsComplexComparisonMove`: a form with values in `𝔤^c` and a gauge
  transformation with values in `G^c` move a gauge field to a configuration on the bonds of a set,
  with the bounds of `eq:comparison` and of `lem:gauged-bound`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.retainedComparisonMoment_le_of_rowGrowthLE`: the second inequality
  of `eq:comparison` for rows of growth `δ/2`.
* `CoreLean.WilsonLoop.DomainSeq.rowGrowthLE_of_le_spacing`: rows of the size `β₁ a_i + β₂` on the
  layer `i` have the growth `δ`, with `β = L² β₁ a_j + β₂` at a site of the layer `j`; and
  `rowGrowthLE_of_pathsMeet`, with the layer `i` replaced by one which every path to the bond meets.
* `CoreLean.WilsonLoop.DomainSeq.complexAxialMinimiser_eqOn_rowPolydiscC`: the identity theorem.
* `CoreLean.WilsonLoop.IsComplexComparisonMove.bounds_of_le_spacing`: the bounds of the move for
  such rows.
* `CoreLean.RetainedVariational.IsSupportedComparisonOn.isComplexComparisonMove`:
  **`prop:comparison`(ii), (iii) at complex data**, for `U^{ax}` at any centre.

## References

* Core, `prop:comparison`, `eq:comparison`, `lem:gauged-bound`, `def:chain-pair`(ii) and the remark
  after the definition, `eq:summation`, `lem:distance`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational Lattices Finset SequenceIndex WalkLocal WalkFamilies PairConcrete
  BlockFormDirichlet.LayerBump _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq S e he R}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Rows which grow with the distance -/

namespace DomainSeq

/-- **Rows of growth `δ`** (Core, the use of `eq:comparison` with bonds near and far): seen from the
site `y`, the row at every bond `c'` of the layers is at most `β e^{δ d(y, c'_-)}`. -/
def RowGrowthLE (D : DomainSeq S e he R) (b : LBond D.toSeqDom → Mat) (δ β : ℝ)
    (y : Site S.size) : Prop :=
  ∀ c, ‖b c‖ ≤ β * Real.exp (δ * D.siteDist y ((S.cells c.scale c.2.1).centre (D.lbondSite c)))

/-- **The second inequality of `eq:comparison` for rows of growth `δ/2`** (Core,
`prop:comparison`(ii), with `eq:summation` at the rate `δ/2`): if, seen from the centre `y` of the
block of `x`, `‖b(c')‖ ≤ β e^{(δ/2) d(y, c'_-)}`, then
`Σ_{c'} e^{-δ d(y, c'_-)}‖b(c')‖ ≤ 8 c₁(½, δ/2) β`. -/
theorem retainedComparisonMoment_le_of_rowGrowthLE {δ : ℝ} (hδ : 0 < δ)
    (hRM : S.L ≤ R * S.L ^ e)
    (hr1 : D.toSeqDom.toContSeq.r1 (1 / 2) (δ / 2) ≤ ((R * S.L ^ e : ℕ) : ℝ))
    {b : LBond D.toSeqDom → Mat} {x : Site S.size} {β : ℝ} (hβ : 0 ≤ β)
    (hb : D.RowGrowthLE b (δ / 2) β (SmallFieldBlocks.bc D.toDomSeq x)) :
    retainedComparisonMoment D.toSeqDom δ univ b (blockPoint (x.cast D.size_eq_N0)) ≤
      8 * D.toSeqDom.toContSeq.c1 (1 / 2) (δ / 2) * β := by
  set y : Bp D.toSeqDom := blockPoint (x.cast D.size_eq_N0) with hy
  have hc (c : LBond D.toSeqDom) :
      ‖b c‖ ≤ β * Real.exp (δ / 2 * D.toSeqDom.dF y.val (initialFine D.toSeqDom c)) := by
    have h := hb c
    change _ ≤ β * Real.exp (δ / 2 * D.siteDist _ (S.levelEmbedding _ _ (D.lbondSite c))) at h
    rwa [siteDist, ← D.bc_toSeqDom_cast, ← D.initialFine_eq_cast_levelEmbedding] at h
  have hsum := retained_background_bond_summation D.toSeqDom (half_pos hδ) hRM hr1 univ y
  have hdist : 0 ≤ retainedDirectionDistance D.toSeqDom univ y.val :=
    Real.sInf_nonneg (by rintro _ ⟨c, -, rfl⟩; exact D.toSeqDom.dF_nonneg _ _)
  have hc1 := c1_nonneg (S := D.toSeqDom) (1 / 2) (δ / 2)
  calc retainedComparisonMoment D.toSeqDom δ univ b y
      ≤ ∑ c, Real.exp (-(δ / 2) * D.toSeqDom.dF y.val (initialFine D.toSeqDom c)) * β := by
        refine sum_le_sum fun c _ ↦
          (mul_le_mul_of_nonneg_left (hc c) (Real.exp_nonneg _)).trans_eq ?_
        rw [mul_left_comm, ← Real.exp_add, mul_comm β]
        ring_nf
    _ ≤ 8 * D.toSeqDom.toContSeq.c1 (1 / 2) (δ / 2) * β := by
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_right
          (hsum.trans (mul_le_of_le_one_right (by positivity) ?_)) hβ
        exact Real.exp_le_one_iff.2 (by nlinarith)

/-- **Rows whose size is that of a layer which every path meets** (Core, `lem:distance`(ii), as in
the proof of `lem:layer-gain`): let every bond `c'` of the layers have an index `m` such that every
path from the centre `y` of the block of a site of the layer `j` to `c'_-` meets a layer with an
index `≥ m`, and `‖b(c')‖ ≤ β₁ a_{m+1} + β₂`.  Then seen from `y` the rows have the growth `δ` with
the number `L² β₁ a_j + β₂`, for `log L ≤ δ RM`: the bond lies at the distance `RM (m - j - 1)` at
least. -/
theorem rowGrowthLE_of_pathsMeet {δ : ℝ} (hδ : 0 ≤ δ)
    (hlog : Real.log S.L ≤ δ * ((R * S.L ^ e : ℕ) : ℝ)) {b : LBond D.toSeqDom → Mat} {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (x : Site S.size)
    (hb : ∀ c : LBond D.toSeqDom, ∃ m, D.PathsMeet m (SmallFieldBlocks.bc D.toDomSeq x)
      ((S.cells c.scale c.2.1).centre (D.lbondSite c)) ∧
        ‖b c‖ ≤ β₁ * S.spacing (m + 1) + β₂) :
    D.RowGrowthLE b δ (S.L ^ 2 * β₁ * S.spacing (D.toDomSeq.sc x) + β₂)
      (SmallFieldBlocks.bc D.toDomSeq x) := fun c ↦ by
  obtain ⟨m, hm, hbc⟩ := hb c
  set j := D.toDomSeq.sc x with hj
  set y := SmallFieldBlocks.bc D.toDomSeq x
  set z := (S.cells c.scale c.2.1).centre (D.lbondSite c)
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hsj := S.spacing_pos j
  have hexp : 1 ≤ Real.exp (δ * D.siteDist y z) :=
    Real.one_le_exp (mul_nonneg hδ (D.siteDist_nonneg _ _))
  have hy : y ∉ D.Ω (j + 1) := fun hmem ↦ by
    have := (mem_sdiff.1 (D.mem_sdiff_sc y)).2
    rw [SmallFieldBlocks.sc_bc] at this
    exact this hmem
  have hdist := hm.le_siteDist hy
  have hsp : S.spacing (m + 1) ≤ S.L ^ 2 * S.spacing j * Real.exp (δ * D.siteDist y z) := by
    obtain hle | hlt := le_or_gt (m + 1) (j + 2)
    · refine (S.spacing_monotone hle).trans ?_
      rw [show j + 2 = j + 1 + 1 from rfl, S.spacing_succ, S.spacing_succ, ← mul_assoc, ← sq]
      exact le_mul_of_one_le_right (by positivity) hexp
    · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_lt hlt
      have hpow : S.spacing (m + 1) = S.L ^ 2 * S.spacing j * (S.L : ℝ) ^ (q + 1) := by
        rw [S.spacing_eq_pow_mul (m + 1), S.spacing_eq_pow_mul j, hq]
        ring
      rw [hpow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Real.exp_log hL₀, ← Real.exp_nat_mul, Real.exp_le_exp]
      have hcast : (m : ℝ) - j - 1 = ((q + 1 : ℕ) : ℝ) := by
        rw [show m = j + 2 + q by omega]
        push_cast
        ring
      rw [hcast] at hdist
      calc ((q + 1 : ℕ) : ℝ) * Real.log S.L
          ≤ ((q + 1 : ℕ) : ℝ) * (δ * ((R * S.L ^ e : ℕ) : ℝ)) := by gcongr
        _ = δ * (((R * S.L ^ e : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ)) := by ring
        _ ≤ δ * D.siteDist y z := by gcongr
  calc ‖b c‖ ≤ β₁ * S.spacing (m + 1) + β₂ := hbc
    _ ≤ β₁ * (S.L ^ 2 * S.spacing j * Real.exp (δ * D.siteDist y z)) +
        β₂ * Real.exp (δ * D.siteDist y z) :=
      add_le_add (mul_le_mul_of_nonneg_left hsp hβ₁) (le_mul_of_one_le_right hβ₂ hexp)
    _ = _ := by ring

/-- **Every path to a bond of the layer `i` meets a layer with an index `≥ i - 1`**: the bond has
its ends in `Ω_{i-1}`. -/
theorem pathsMeet_lbondSite (hRM : 2 * S.L ≤ R * S.L ^ e) (y : Site S.size)
    (c : LBond D.toSeqDom) :
    D.PathsMeet (c.scale - 1) y ((S.cells c.scale c.2.1).centre (D.lbondSite c)) :=
  .of_mem (D.bondCells_subset_Ω_pred hRM c.2.1 (D.mem_layerBonds_lbondSite c)
    (S.centre_mem_bondCells_left _ _))

/-- **Rows of the size of the spacing of their layer** (Core, `lem:distance`(ii), as in the proof of
`lem:layer-gain`): if the row at a bond of the layer `i` is at most `β₁ a_i + β₂`, then seen from
the centre of the block of a site of the layer `j` the rows have the growth `δ` with the number
`L² β₁ a_j + β₂`, for `log L ≤ δ RM`. -/
theorem rowGrowthLE_of_le_spacing (hRM : 2 * S.L ≤ R * S.L ^ e) {δ : ℝ} (hδ : 0 ≤ δ)
    (hlog : Real.log S.L ≤ δ * ((R * S.L ^ e : ℕ) : ℝ)) {b : LBond D.toSeqDom → Mat} {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hb : ∀ c, ‖b c‖ ≤ β₁ * S.spacing c.scale + β₂)
    (x : Site S.size) :
    D.RowGrowthLE b δ (S.L ^ 2 * β₁ * S.spacing (D.toDomSeq.sc x) + β₂)
      (SmallFieldBlocks.bc D.toDomSeq x) :=
  rowGrowthLE_of_pathsMeet hδ hlog hβ₁ hβ₂ x fun c ↦ ⟨c.scale - 1, pathsMeet_lbondSite hRM _ c,
    (hb c).trans (by gcongr; exact S.spacing_monotone (by omega))⟩

end DomainSeq

/-! ### The identity theorem for the minimiser at complex data -/

namespace DomainSeq

/-- **Rows of `𝔤` are the rows of a field of `𝔤`**, `0` off the bonds of the layers. -/
theorem exists_lieRows_eq (hG : G.LieInput) {b : LBond D.toSeqDom → Mat} (hb : ∀ c, b c ∈ G.lie) :
    ∃ B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG,
      D.lieRows hG B = b ∧ ∀ j b', ‖LieSpace.val (B j b')‖ ≤ ‖b‖ := by
  classical
  refine ⟨fun j b' ↦ if h : ∃ hj, b' ∈ D.layerBonds j hj then
    LieSpace.mk (b (D.toLBond h.1 b' h.2)) (hb _) else 0, funext fun c ↦ ?_, fun j b' ↦ ?_⟩
  · rw [lieRows_apply, dite_eq_left ⟨c.2.1, D.mem_layerBonds_lbondSite c⟩]
    exact congrArg b (D.layerBondEquiv.right_inv c)
  · dsimp only
    split_ifs with h
    · exact norm_le_pi_norm b _
    · simp

/-- **The rows of two data of `G` which lie in the complex polydisc lie in the real one** (Core,
`lem:logarithm`(ii)): where the logarithms are defined, they are `i` times hermitian matrices. -/
theorem dataRows_mem_rowPolydisc_of_mem_rowPolydiscC {V V₀ : Data G S} {ρ : ℝ}
    (h : ∀ c, ‖((V.toLayer D c * (V₀.toLayer D c)⁻¹ : GLN) : Mat) - 1‖ < 1)
    (hB : D.dataRows V V₀ ∈ rowPolydiscC G (LBond D.toSeqDom) ρ) :
    D.dataRows V V₀ ∈ rowPolydisc G (LBond D.toSeqDom) ρ := by
  refine ⟨fun c ↦ ?_, hB.2⟩
  have hmem : V.toLayer D c * (V₀.toLayer D c)⁻¹ ∈ G.carrier :=
    G.carrier.mul_mem (Data.toLayer_mem D V c) (G.carrier.inv_mem (Data.toLayer_mem D V₀ c))
  have hsa : IsSelfAdjoint (D.dataRows V V₀ c) :=
    isSelfAdjoint_neg_I_smul_logM (G.unitary _ hmem) (h c)
  have := realPart_mem_lie (hB.1 c)
  rwa [hsa.coe_realPart] at this

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {W : Finset (Site S.size)} {a₀v a₁v B₃ : ℝ} {V₀ : Data G S} {U₀ : GField G S.size} {ρ B₆ : ℝ}

/-- **The minimiser at complex data is the continuation of the minimiser** (Core, the remark after
`def:chain-pair`: "in general it is the continuation of this configuration as a holomorphic function
of the data"): let `V(B)` be data which depend holomorphically on rows `B` in the complex polydisc
of radius `s` over a finite index set, and at which `U^{ax}` is defined, for the regular data `V₀`
with the minimiser `U₀`; and at the real rows let them be regular data of `G` whose minimiser in the
axial gauge is `F(B)` on the bond `b` of `W`, `F` holomorphic.  Then `U^{ax}(V(B))(b) = F(B)` at the
complex rows. -/
theorem complexAxialMinimiser_eqOn_rowPolydiscC (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃)
    (hW : D.HasCollar W) (hV₀ : IsRegularData hr D W V₀ a₁v)
    (hU₀ : SupportField.restrict W U₀ =
      axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀v a₁v V₀)
    {ι : Type*} [Fintype ι] {s : ℝ} {V : (ι → Mat) → LBond D.toSeqDom → GLN}
    (hdef : ∀ B ∈ rowPolydiscC G ι s, D.IsComplexAxialMinimiserDefined hG W a₀v V₀ U₀ ρ B₆ (V B))
    (hV : ∀ B ∈ rowPolydiscC G ι s, ∀ c, AnalyticAt ℂ (fun B ↦ (V B c : Mat)) B)
    {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn W) {F : (ι → Mat) → Mat}
    (hF : AnalyticOnNhd ℂ F (rowPolydiscC G ι s))
    (hreal : ∀ B ∈ rowPolydisc G ι s, ∃ V' : Data G S, V B = V'.toLayer D ∧
      IsRegularData hr D W V' a₁v ∧
      ((axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀v a₁v V' ⟨b, hb⟩ : GLN) : Mat) =
        F B) :
    Set.EqOn (fun B ↦ (D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ (V B) b.1 b.2 : Mat)) F
      (rowPolydiscC G ι s) := by
  refine eqOn_rowPolydiscC_of_eqOn_rowPolydisc hG
    (fun B hB ↦ (hdef B hB).analyticAt hW.Ω_one_subset (hV B hB) hb) hF fun B hB ↦ ?_
  obtain ⟨V', hV', hreg, hF'⟩ := hreal B hB
  have h := hdef B (rowPolydisc_subset_rowPolydiscC hB)
  rw [hV'] at h
  have hmem := dataRows_mem_rowPolydisc_of_mem_rowPolydiscC h.norm_mul_inv_sub_one_lt
    h.layerRows_mem
  simp only [hV']
  rw [complexAxialMinimiser_toLayer H hW h.isSupportBackgroundBase hV₀ hU₀ hreg hmem
    h.norm_mul_inv_sub_one_lt hb, hF']

end DomainSeq

/-! ### The comparison at complex data -/

/-- **The move to a configuration at complex data** (Core, `prop:comparison`(ii), (iii),
`lem:gauged-bound`), for a sequence `D`, a gauge field `V` on the fine lattice and rows `b` with
values in `𝔤^c`: a form `H` with values in `𝔤^c` and a gauge transformation `w` with values in
`G^c` such that the configuration `U'` is `(e^{ia₀H}V)^w` on the bonds in `W`, and at the sites `x`
from which the rows have the growth `δ/2` with the number `β` (`DomainSeq.RowGrowthLE`) the left
side of `eq:comparison` is at most `C β` and `‖w(x) - 1‖ ≤ C' C β`. -/
structure IsComplexComparisonMove (D : DomainSeq S e he R) (W : Finset (Site S.size))
    (V : GField G S.size) (δ C C' : ℝ) (b : LBond D.toSeqDom → Mat) (U' : Config N S.size)
    (H : Form1 N S.size) (w : Site S.size → GLN) : Prop where
  /-- The configuration is the moved field on the bonds in `W`. -/
  eq_gauge_moveC : ∀ c ∈ bondsIn W, U' c.1 c.2 =
    (AverageHolo.moveC V.toConfig ((S.spacing 0 : ℂ) • H)).gauge w c.1 c.2
  mem_lieC : ∀ μ x, H μ x ∈ G.lieC
  gauge_mem_complexified : ∀ x, w x ∈ G.complexified
  /-- The bound `eq:comparison` of `H`. -/
  size_le : ∀ (x : Site S.size) (β : ℝ), 0 ≤ β →
    D.RowGrowthLE b (δ / 2) β (SmallFieldBlocks.bc D.toDomSeq x) →
    comparisonFieldSize V H (S.spacing (D.toDomSeq.sc x)) x ≤ C * β
  /-- The bound of `w - id` (`lem:gauged-bound`). -/
  norm_gauge_sub_one_le : ∀ (x : Site S.size) (β : ℝ), 0 ≤ β →
    D.RowGrowthLE b (δ / 2) β (SmallFieldBlocks.bc D.toDomSeq x) →
    ‖((w x : GLN) : Mat) - 1‖ ≤ C' * (C * β)

/-- **The bounds of the move across the layers** (Core, `eq:comparison` with `lem:distance`(ii), as
in the proof of `lem:layer-gain`): if the rows on the bonds of the layer `i` are at most
`β₁ a_i + β₂`, then at a site of the layer `j` the left side of `eq:comparison` is at most
`C (L² β₁ a_j + β₂)`, and `‖w - 1‖` at most `C'` times this, for `log L ≤ ½ δ RM`. -/
theorem IsComplexComparisonMove.bounds_of_le_spacing {W : Finset (Site S.size)}
    {V : GField G S.size} {δ C C' : ℝ} {b : LBond D.toSeqDom → Mat} {U' : Config N S.size}
    {H : Form1 N S.size} {w : Site S.size → GLN} (h : IsComplexComparisonMove D W V δ C C' b U' H w)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hδ : 0 ≤ δ)
    (hlog : Real.log S.L ≤ δ / 2 * ((R * S.L ^ e : ℕ) : ℝ)) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁)
    (hβ₂ : 0 ≤ β₂) (hb : ∀ c, ‖b c‖ ≤ β₁ * S.spacing c.scale + β₂) (x : Site S.size) :
    comparisonFieldSize V H (S.spacing (D.toDomSeq.sc x)) x ≤
        C * (S.L ^ 2 * β₁ * S.spacing (D.toDomSeq.sc x) + β₂) ∧
      ‖((w x : GLN) : Mat) - 1‖ ≤
        C' * (C * (S.L ^ 2 * β₁ * S.spacing (D.toDomSeq.sc x) + β₂)) :=
  have hx := DomainSeq.rowGrowthLE_of_le_spacing hRM (by positivity : 0 ≤ δ / 2) hlog hβ₁ hβ₂ hb x
  have hβ : 0 ≤ S.L ^ 2 * β₁ * S.spacing (D.toDomSeq.sc x) + β₂ := by
    have := S.spacing_pos (D.toDomSeq.sc x)
    positivity
  ⟨h.size_le x _ hβ hx, h.norm_gauge_sub_one_le x _ hβ hx⟩

/-- **Comparison of two minimisers at complex data** (Core, `prop:comparison`(ii), (iii) with the
remark after `def:chain-pair`): let `V` be a field in the axial gauge whose restriction to `W` is
minimal, let the data `V'` agree with its averages on the layers in `W`, let `(φ, w)` be the pair of
the proposition, and let `s ≤ ρ`.  Let the minimiser `U^{ax}` at the regular data `V₀` with the
minimiser `U₀` be defined at the data `e^{ib}V'` for all rows `b` of `𝔤^c` with `‖b‖ ≤ s`, and let
these data be regular with a small constant for the rows of `𝔤`.  Then for all rows `b` of `𝔤^c`
with `‖b‖ ≤ s`, `U^{ax}(e^{ib}V')` is the moved field `(e^{ia₀𝓗'(b)}V)^{w(b)}` on `W`, with the
numbers `C = 16 B₆ c₁(½, δ₂/2)`, `C' = C_tm`.

The minimiser `U^{ax}` may be formed at any centre `(V₀, U₀)`, not only at `(V', V)`. -/
theorem _root_.CoreLean.RetainedVariational.IsSupportedComparisonOn.isComplexComparisonMove
    [NeZero N] [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {W : Finset (Site S.size)} {V : GField G S.size} {Q : ComparisonConstants}
    {Ω : Set (Tor (ellT S.L S.mT))}
    {φ : (LBond D.toSeqDom → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
    {w : (LBond D.toSeqDom → Mat) → Site (SequenceAverages.N0 D.toSeqDom) → GLN}
    (hφ : IsSupportedComparisonOn D.toSeqDom hG
      (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) Ω
      ((Data.averages hr V).toLayer D) (V.toConfig.cast D.size_eq_N0) Q φ w)
    (hmin : IsMinimal hr D W hG Q.a₀ (Data.averages hr V) (SupportField.restrict W V))
    (hax : D.IsAxialGauge (TransportRule.mean S hr hG) hr V)
    (hc : Q.a₀ ≤ regAvgSmallConst G r S.L)
    (hr1 : D.toSeqDom.toContSeq.r1 (1 / 2) Q.δ₂ ≤ ((R * S.L ^ e : ℕ) : ℝ))
    (hr2 : D.toSeqDom.toContSeq.r1 (1 / 2) (Q.δ₂ / 2) ≤ ((R * S.L ^ e : ℕ) : ℝ))
    {a₀v a₁v B₃ : ℝ} (hK : D.MinimiserHyp hr W hG a₀v a₁v B₃) {ε₁ s : ℝ} (hε₁₀ : 0 ≤ ε₁)
    (hε₁ : ε₁ ≤ a₁v) (hεa : B₃ * ε₁ ≤ Q.a₀) (hs : s ≤ Q.ρ) {V' : Data G S}
    (hV' : V'.EqOnLayers D W (Data.averages hr V))
    (hreg : ∀ B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG,
      (∀ j b, ‖LieSpace.val (B j b)‖ ≤ s) →
      IsRegularData hr D W (Data.expMul hG B V') ε₁)
    {V₀ : Data G S} {U₀ : GField G S.size} {ρ B₆ : ℝ} (hV₀ : IsRegularData hr D W V₀ a₁v)
    (hU₀ : SupportField.restrict W U₀ =
      axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀v a₁v V₀)
    (hdef : ∀ b ∈ rowPolydiscC G (LBond D.toSeqDom) s,
      D.IsComplexAxialMinimiserDefined hG W a₀v V₀ U₀ ρ B₆
        (retainedBackgroundMovedData (V'.toLayer D) b))
    {b : LBond D.toSeqDom → Mat} (hb : b ∈ rowPolydiscC G (LBond D.toSeqDom) s) :
    IsComplexComparisonMove D W V Q.δ₂ (16 * Q.B₆ * D.toSeqDom.toContSeq.c1 (1 / 2) (Q.δ₂ / 2))
      Q.Ctm b (D.complexAxialMinimiser hG W V₀ U₀ ρ B₆
        (retainedBackgroundMovedData (V'.toLayer D) b))
      (Form1.cast D.size_eq_N0.symm (φ b)) fun x ↦ w b (x.cast D.size_eq_N0) := by
  have hd := D.size_eq_N0
  have hbQ : b ∈ rowPolydiscC G (LBond D.toSeqDom) Q.ρ := rowPolydiscC_mono hs hb
  have hB₆ := Q.B₆_nonneg
  have hbd (x : Site S.size) (β : ℝ) (hβ : 0 ≤ β)
      (hx : D.RowGrowthLE b (Q.δ₂ / 2) β (SmallFieldBlocks.bc D.toDomSeq x)) :
      2 * Q.B₆ * retainedComparisonMoment D.toSeqDom Q.δ₂ univ b (blockPoint (x.cast hd)) ≤
        16 * Q.B₆ * D.toSeqDom.toContSeq.c1 (1 / 2) (Q.δ₂ / 2) * β :=
    (mul_le_mul_of_nonneg_left (DomainSeq.retainedComparisonMoment_le_of_rowGrowthLE Q.δ₂_pos
      (by have := hK.two_mul_L_le; omega) hr2 hβ hx) (by positivity)).trans_eq (by ring)
  refine ⟨fun c hc' ↦ Units.ext ?_, fun μ x ↦ ?_, fun x ↦ hφ.gauge_mem_complexified b hbQ _,
    fun x β hβ hx ↦ ?_, fun x β hβ hx ↦ ?_⟩
  · refine DomainSeq.complexAxialMinimiser_eqOn_rowPolydiscC (s := s)
      hK.toMinimiserUniquenessHyp hK.hasCollar hV₀ hU₀ hdef (fun B _ c' ↦ ?_) hc'
      (F := fun B ↦ (((AverageHolo.moveC V.toConfig ((S.spacing 0 : ℂ) •
        Form1.cast hd.symm (φ B))).gauge (fun x ↦ w B (x.cast hd)) c.1 c.2 : GLN) : Mat))
      (fun B hB ↦ ?_) (fun B hB ↦ ?_) hb
    · exact retained_background_moved_data_analyticAt _ B c'
    · have hφB := (((Form1.castL (N := N) hd.symm).analyticAt _).comp_of_eq
        (hφ.analyticOnNhd B (rowPolydiscC_mono hs hB)) rfl).fun_const_smul (c := (S.spacing 0 : ℂ))
      exact Config.analyticAt_gauge_apply_of_analyticAt (AverageHolo.analyticAt_moveC_apply
        (fun _ _ ↦ analyticAt_const) hφB)
        (fun x ↦ hφ.analyticOnNhd_gauge _ B (rowPolydiscC_mono hs hB)) c.1 c.2
    · obtain ⟨B', hB', hBn⟩ := DomainSeq.exists_lieRows_eq hG hB.1
      have hBs (j b') : ‖LieSpace.val (B' j b')‖ ≤ s := (hBn j b').trans hB.2
      obtain ⟨hH, hw, h⟩ := hφ.isComparisonMove hmin hK.two_mul_L_le hK.hasCollar hc hr1
        (B := B') fun j b' ↦ (hBs j b').trans hs
      have heq := hV'.expMul hG B'
      have hreg' := hreg B' hBs
      refine ⟨Data.expMul hG B' V', ?_, hreg'.mono hε₁, ?_⟩
      · rw [DomainSeq.toLayer_expMul, hB']
      · subst hB'
        rw [heq.axialMinimiser_eq hK.two_mul_L_le hK.hasCollar, h.axialMinimiser_eq hax hK hε₁₀ hε₁
          ((heq.isRegularData_iff hK.two_mul_L_le hK.hasCollar).1 hreg') hεa]
        rfl
  · rw [Form1.cast_apply_eq]
    exact hφ.mem_lieC b hbQ _ _
  · refine le_trans (le_of_eq ?_) ((hφ.size_le b hbQ (x.cast hd)).trans (hbd x β hβ hx))
    have hHc : φ b = Form1.cast hd (Form1.cast hd.symm (φ b)) := by
      rw [Form1.cast_cast, Form1.cast_rfl]
    rw [D.sc_toSeqDom_cast, D.sp_toSeqDom]
    conv_rhs => rw [hHc]
    simp only [retainedBackgroundGradient, PairConcrete.aC, D.a0_toSeqDom, Dfw_cast, Ds2_D1_cast,
      Lap_cast, Form1.cast_apply_cast, comparisonFieldSize]
  · exact (hφ.norm_gauge_sub_one_le hbQ (x.cast hd)).trans
      (mul_le_mul_of_nonneg_left (hbd x β hβ hx) Q.Ctm_pos.le)

end CoreLean.WilsonLoop
