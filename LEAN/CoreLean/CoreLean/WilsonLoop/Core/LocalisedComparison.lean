module

public import CoreLean.WilsonLoop.Core.CellCentreDistance
public import CoreLean.WilsonLoop.Core.ComparisonAverages
public import CoreLean.WilsonLoop.Core.CriticalFields
public import CoreLean.WilsonLoop.Core.LayerDeviation
public import CoreLean.WilsonLoop.Core.MinimiserLocality
public import CoreLean.WilsonLoop.Core.SupportBridge
public import CoreLean.WilsonLoop.Core.SupportedTheorems
public import CoreLean.LP5k
public import CoreLean.P3B13a
public import CoreLean.RetainedSupportMovedMinimiserUniform

@[expose] public section

/-!
# The comparison of two critical fields in the axial gauge on our lattices

Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:comparison`, as `lem:localised-background`(iii)
uses it: `CoreLean.RetainedVariational` proves the comparison for its sequences on the torus
(`CoreLean.WilsonLoop.exists_comparison_averages`), and this file reads it for the sequences of domains
of `Core/Sequence.lean` and fields on supports.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.ef_mem_Δy_iff_cubeOf_eq`, `DomainSeq.determiningBlockOfFine_scale`: the determining
  block of a fine site is its cell of the scale `j(x)`.
* `CoreLean.WilsonLoop.DomainSeq.dinf_le_mul_dF`: if `Ω_{J+1} = ∅`, the weighted distance of two fine sites
  is at least their `ℓ^∞`-distance in units of `a_J` (`lem:distance`).
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open Lattices SeqDom SequenceIndex MultiscaleAverages RetainedGauge RetainedVariational Blocks

namespace DomainSeq

section Geometry

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

/-- **The determining block of a point of `𝐁`** consists of the sites of its cell. -/
theorem ef_mem_Δy_iff_cubeOf_eq (p : BPt D.toSeqDom) (x : Site S.size) :
    D.toSeqDom.ef (x.cast D.size_eq_N0) ∈ D.toSeqDom.Δy p.val ↔ (S.cells p.val.1 p.2.1).cubeOf x = D.bptSite p := by
  rw [SeqDom.mem_Δy, and_iff_left (D.toSeqDom.ef_mem_TL0 _), D.ef_eq_emb, Site.cast_symm_cast]
  refine Iff.trans ?_ ((S.emb_mem_cell_centre_iff (he := by have : p.val.1 ≤ S.k := p.2.1; omega)).trans CubeGrid.mem_sites)
  rw [show S.emb ((S.grid p.val.1 _).centre (D.bptSite p)) = p.val.2 from D.emb_centre_bptSite p]
  exact Iff.rfl

/-- The order of the determining block of a fine site is the scale of the site. -/
theorem determiningBlockOfFine_scale (x : Site S.size) :
    (determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0)).val.1 = D.toDomSeq.sc x := by
  set p := determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0)
  refine (D.cubeOf_mem_layer_iff (hj := p.2.1)).1 ?_
  rw [(D.ef_mem_Δy_iff_cubeOf_eq p x).1 (mem_determiningBlockOfFine _ _)]
  exact D.mem_layer.2 (D.centre_bptSite_mem p)

/-- The determining block of a fine site `x'` consists of the sites of its cell of the scale `j(x')`. -/
theorem ef_mem_Δy_determiningBlockOfFine_iff (x x' : Site S.size) :
    D.toSeqDom.ef (x.cast D.size_eq_N0) ∈ D.toSeqDom.Δy (determiningBlockOfFine D.toSeqDom (x'.cast D.size_eq_N0)).val ↔
      (S.cells _ (D.toDomSeq.sc_le x')).cubeOf x = (S.cells _ (D.toDomSeq.sc_le x')).cubeOf x' := by
  rw [ef_mem_Δy_iff_cubeOf_eq, ← (D.ef_mem_Δy_iff_cubeOf_eq _ x').1 (mem_determiningBlockOfFine _ _)]
  have key : ∀ (j : ℕ) (hj : j ≤ S.k), j = D.toDomSeq.sc x' → ((S.cells j hj).cubeOf x = (S.cells j hj).cubeOf x' ↔
      (S.cells _ (D.toDomSeq.sc_le x')).cubeOf x = (S.cells _ (D.toDomSeq.sc_le x')).cubeOf x') := by
    rintro j hj rfl
    exact Iff.rfl
  exact key _ _ (D.determiningBlockOfFine_scale x')

/-- **The weighted distance is at least the distance in units of the largest spacing** (Core,
`lem:distance`): if `Ω_{J+1} = ∅`, then `|x - x'|_∞ ≤ L^J d'(x, x')` for fine sites. -/
theorem dinf_le_mul_dF {J : ℕ} (hJ : D.Ω (J + 1) = ∅) (x x' : Site S.size) :
    (dinf x x' : ℝ) ≤ (S.L : ℝ) ^ J * D.toSeqDom.dF (x.cast D.size_eq_N0) (x'.cast D.size_eq_N0) := by
  have hJ' : (D.toSeqDom.toContSeq).D.Ω (J + 1) = ∅ :=
    (D.toSeqDom.toContSeq_Ω (J + 1)).trans ((congrArg S.toTorus hJ).trans S.toTorus_empty)
  have h1 := dist1_le_mul_wdist (D.toSeqDom.toContSeq).D hJ' (D.toSeqDom.ef (x.cast D.size_eq_N0)) (D.toSeqDom.ef (x'.cast D.size_eq_N0))
  have ha : (D.toSeqDom.toContSeq).D.a J = S.spacing J := (D.toSeqDom.sp_eq_aa J).symm.trans (S.sp_eq_spacing J)
  have hs := S.spacing_pos 0
  have hx : ∀ w : Site S.size, D.toSeqDom.ef (w.cast D.size_eq_N0) = S.emb w := fun w => by rw [D.ef_eq_emb, Site.cast_symm_cast]
  have h2 : dist (S.emb x) (S.emb x') ≤ S.spacing J * D.toSeqDom.dF (x.cast D.size_eq_N0) (x'.cast D.size_eq_N0) := by
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (wdist_ne_top _ _ _)) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (dist1_nonneg _ _), ENNReal.toReal_ofReal (by rw [ha]; exact (S.spacing_pos J).le), ha] at h3
    refine le_trans ?_ h3
    rw [hx, hx]
    refine (dist_pi_le_iff (dist1_nonneg _ _)).2 fun ν => ?_
    rw [dist_eq_norm]
    exact Finset.single_le_sum (f := fun ν => ‖S.emb x ν - S.emb x' ν‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ ν)
  rw [S.dist_emb, S.spacing_eq_pow_mul J, mul_right_comm] at h2
  exact le_of_mul_le_mul_right h2 hs

end Geometry

section Comparison

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The fields on `W` with small plaquettes**, the first condition of `regularFields`: at the plaquettes of `W ∩ Ω_j` the deviation is at most `α(a₀/a_j)²`. -/
def plaqFields {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) (W : Finset (Site S.size)) (α : ℝ) : Set (SupportField G W) :=
  {U | ∀ j ≤ S.k, ∀ p ∈ plaquettesIn (W ∩ D.Ω j), (plaqDev (U.extend 1) p : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2}

omit [NeZero N] [CompactSpace G.carrier] in
/-- The plaquettes of a field of `plaqFields`, read with any background. -/
theorem plaqDev_extend_le_of_mem_plaqFields {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) {W : Finset (Site S.size)} {α : ℝ} (hα : 0 ≤ α)
    {U : SupportField G W} (hU : U ∈ plaqFields D W α) (B : GField G S.size) {j : ℕ} (hj : j ≤ S.k) {x : Site S.size} {ν ρ : Fin 4}
    (hx : plaqCorners x ν ρ ⊆ W ∩ D.Ω j) : (plaqDev (U.extend B) (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2 := by
  refine plaqDev_le_of_forall_mem_plaquettesIn (by positivity) (fun p hp ↦ ?_) hx
  rw [SupportField.plaqDev_extend_congr B 1 U (plaquettesIn_mono Finset.inter_subset_left hp)]
  exact hU j hj p hp

/-- **A field with small plaquettes on a support is in the domain of the average of the order `i` at a bond** whose blocks lie in the
support and in `Ω_{i-1}`. -/
theorem extend_mem_fineAvgDomainOn_bondCells {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} (hr : G.IsLogRadius r)
    (hG : G.LieInput) {W : Finset (Site S.size)} {a : ℝ} (ha : 0 ≤ a) (hc : a ≤ regAvgSmallConst G r S.L) {U : SupportField G W}
    (hU : U ∈ plaqFields D W a) (B : GField G S.size) {i : ℕ} (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i))
    (hb : S.bondCells hi b ⊆ W) (hb' : S.bondCells hi b ⊆ D.Ω (i - 1)) : U.extend B ∈ fineAvgDomainOn S hr (S.bondCells hi b) i hi :=
  mem_fineAvgDomainOn_of_plaqDev_le_of_cells S hr hi (S.isUnion_bondCells hi b) ha hc fun _ _ _ hx =>
    plaqDev_extend_le_of_mem_plaqFields D ha hU B ((Nat.sub_le i 1).trans hi) (Finset.subset_inter (hx.trans hb) (hx.trans hb'))

/-- The averages of a field on a support at a bond with both blocks in it do not read the background. -/
theorem fieldAverage_extend_congr {S : Scales} (hr : G.IsLogRadius r) {W : Finset (Site S.size)} (U : SupportField G W) (B B' : GField G S.size)
    {i : ℕ} (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) (hb : S.bondCells hi b ⊆ W) :
    fieldAverage S hr i hi (U.extend B) b.1 b.2 = fieldAverage S hr i hi (U.extend B') b.1 b.2 :=
  fieldAverage_apply_congr_of_bondCells S hr hi b fun _ _ hx hx' => SupportField.extend_congr _ _ U (mem_bondsIn.2 ⟨hb hx, hb hx'⟩)

/-- **The regularity on a support reads the data on the bonds of the layers in it only** (Core, `def:regular-data`,
`def:support`(ii)): on the plaquettes of the data of `Γ_j` the data are `V_j` at the bonds with an end in `Ω_j`, which are bonds of the
layer, and the averages of `V_{j-1}` at the others, whose blocks lie in `Ω_{j-1} \ Ω_j` and in the support. -/
theorem isRegularData_congr_of_layerBonds {hr : G.IsLogRadius r} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}
    (hRM : 2 * S.L ≤ R * S.L ^ e) {W : Finset (Site S.size)} (hW₁ : D.Ω 1 ⊆ W) (hWc : (S.grid 1 (S.one_le_mT.trans le_self_add)).IsUnion W)
    {V V' : Data G S} (h : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W →
      V i b.1 b.2 = V' i b.1 b.2) {ε₁ : ℝ} : IsRegularData hr D W V ε₁ ↔ IsRegularData hr D W V' ε₁ := by
  refine isRegularData_congr_on fun j hj p hp hpW b hb => ?_
  obtain ⟨y, μ, ν⟩ := p
  obtain ⟨hμν, ⟨x, hx, hxΩ⟩, hout⟩ := D.mem_layerPlaquettes.1 hp
  obtain ⟨c₀, c₁, c₂, c₃, -⟩ := DomainSeq.centre_mem_plaqCornerSites hj y μ ν
  have hcor : ∀ w ∈ plaqCorners y μ ν, (S.cells j hj).centre w ∈ DomainSeq.plaqCornerSites j hj (y, μ, ν) := fun w hw => by
    simp only [plaqCorners, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
  have hb₁' := hcor _ hb₁
  have hb₂' := hcor _ hb₂
  by_cases hin : (S.cells j hj).centre b.2 ∈ D.Ω j ∨ (S.cells j hj).centre (b.2 + unit _ b.1) ∈ D.Ω j
  · rw [dataPlaqField_apply_of_mem hr D V hj hin, dataPlaqField_apply_of_mem hr D V' hj hin]
    exact h j hj b (D.mem_layerBonds.2 ⟨hin, hout _ hb₁', hout _ hb₂'⟩) (hpW hb₁') (hpW hb₂')
  cases j with
  | zero => exact absurd (Or.inl (D.Ω_zero ▸ Finset.mem_univ _)) hin
  | succ n =>
    obtain ⟨q, rfl⟩ : ∃ q, (S.cells (n + 1) hj).centre q = x := by
      simp only [DomainSeq.plaqCornerSites, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    have hcells := D.bondCells_subset_sdiff hRM hj (not_or.1 hin).1 (not_or.1 hin).2 hxΩ
      (DomainSeq.touch_of_mem_plaqCornerSites hμν.ne hb₁' hx) (DomainSeq.touch_of_mem_plaqCornerSites hμν.ne hb₂' hx)
    have hcellsW : S.bondCells hj b ⊆ W := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact S.bondCells_subset hj hWc (hpW hb₁') (hpW hb₂')
      · exact hcells.trans (Finset.sdiff_subset.trans ((D.Ω_anti hn).trans hW₁))
    refine dataPlaqField_succ_apply_congr_of_notMem hr D hj (S.isUnion_bondCells hj b) hin (S.centre_mem_bondCells_left hj b)
      (S.centre_mem_bondCells_right hj b) (eqOnBondsIn_toConfig_iff.2 fun b' hb' => ?_)
    obtain ⟨h1, h2⟩ := mem_bondsIn.1 hb'
    have h3 := CubeGrid.mem_pointsIn.1 h1
    have h4 := CubeGrid.mem_pointsIn.1 h2
    exact h n _ b' (D.mem_layerBonds.2 ⟨Or.inl (Finset.mem_sdiff.1 (hcells h3)).1, (Finset.mem_sdiff.1 (hcells h3)).2, (Finset.mem_sdiff.1 (hcells h4)).2⟩)
      (hcellsW h3) (hcellsW h4)

/-- **The plaquettes of a regular field on a support in a second sequence with smaller domains**, in upstream's form. -/
theorem hs_plaq_extend_cast_le (hG : G.LieInput) {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
    {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'} (hΩ : ∀ i, D'.Ω i ⊆ D.Ω i) {W W' : Finset (Site S.size)} (hW'W : W' ⊆ W)
    {a : ℝ} (ha : 0 ≤ a) {U : SupportField G W} (hUr : U ∈ plaqFields D W a) (i : ℕ) (μ ν : Fin 4) (x : Site (SequenceAverages.N0 D'.toSeqDom))
    (_ : μ ≠ ν) (hx : LatticePaths.PlaqIn (D'.toSeqDom.ef ⁻¹' D'.toSeqDom.Ω i ∩ Site.cast D'.size_eq_N0 '' (W' : Set (Site S.size))) μ ν x) :
    CoreLean.hs ((CoreLean.plaq ((U.extend 1).toConfig.cast D'.size_eq_N0) μ ν x : Mat) - 1) ≤
      a * (SequenceAverages.a0 D'.toSeqDom / sp D'.toSeqDom.L D'.toSeqDom.k i) ^ 2 := by
  have hef : ∀ w : Site S.size, D'.toSeqDom.ef (w.cast D'.size_eq_N0) = S.emb w := fun w => by rw [D'.ef_eq_emb, Site.cast_symm_cast]
  have hik : i ≤ S.k := by
    by_contra hlt
    have h1 := hx.1.1
    rw [Set.mem_preimage, D'.toSeqDom.Ω_top i (not_le.1 hlt)] at h1
    exact h1
  have hmem : ∀ w : Site S.size, w.cast D'.size_eq_N0 ∈ D'.toSeqDom.ef ⁻¹' D'.toSeqDom.Ω i ∩ Site.cast D'.size_eq_N0 '' (W' : Set (Site S.size)) →
      w ∈ W ∩ D.Ω i := fun w hw => by
    have h1 : S.emb w ∈ D'.toSeqDom.Ω i := (hef w) ▸ hw.1
    exact Finset.mem_inter.2 ⟨hW'W (Finset.mem_coe.1 (Site.cast_mem_image_cast.1 hw.2)), hΩ i (D'.emb_mem_toSeqDom_Ω.1 h1)⟩
  have h2 : BlockHolonomies.PlaqBoundHS ((U.extend 1).toConfig.cast D'.size_eq_N0) (D'.toSeqDom.ef ⁻¹' D'.toSeqDom.Ω i ∩ Site.cast D'.size_eq_N0 '' (W' : Set (Site S.size)))
      (a * (S.spacing 0 / S.spacing i) ^ 2) := by
    rw [← GField.toConfig_cast, plaqBoundHS_cast_iff]
    intro μ ν w hw
    refine plaqDev_extend_le_of_mem_plaqFields D ha hUr 1 hik (plaqIn_coe_iff.1 ⟨hmem _ hw.1, hmem _ ?_, hmem _ ?_, hmem _ ?_⟩)
    · exact hw.2.1
    · exact hw.2.2.1
    · exact hw.2.2.2
  have h3 : SequenceAverages.a0 D'.toSeqDom / sp D'.toSeqDom.L D'.toSeqDom.k i = S.spacing 0 / S.spacing i := by
    show eta S.L S.k / sp S.L S.k i = _
    rw [S.eta_eq_spacing_zero, S.sp_eq_spacing]
  rw [h3]
  exact h2 μ ν x hx

/-- **The exponent of the data over the averages of a regular field** (Core, the proof of `lem:localised-background`, "The
function `B`"): if the data `V'` differ from the averages of a regular field `U` by at most `β ≤ r_G` on the bonds of the layers of a
second sequence in its support `W'`, there is a function `B` with values in `𝔤`, `‖B‖ ≤ 2β`, such that `e^{iB}` times the averages are
the data on these bonds, and `B = 0` at the bonds where the two agree and off the support. -/
theorem exists_layerData_exponent (hr : G.IsLogRadius r) (hG : G.LieInput) {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
    [NeZero R] [NeZero R'] {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'} (hRM' : 2 * S.L ≤ R' * S.L ^ e') {W W' : Finset (Site S.size)}
    (hcol' : SupportCollar D'.toSeqDom (Site.cast D'.size_eq_N0 '' (W' : Set (Site S.size)))) (hΩ : ∀ i, D'.Ω i ⊆ D.Ω i) (hW'W : W' ⊆ W)
    {a : ℝ} (ha : 0 ≤ a) (hac : a ≤ regAvgSmallConst G r S.L) {U : SupportField G W} (hUr : U ∈ plaqFields D W a) (Bg : GField G S.size)
    (V' : Data G S) {β : ℝ} (hβ : 0 ≤ β) (hβr : β ≤ r)
    (hdiff : ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W' → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W' →
      ‖((fieldAverage S hr i hi (U.extend Bg) b.1 b.2 : GLN) : Mat) - (V' i b.1 b.2 : GLN)‖ ≤ β) :
    ∃ B : LBond D'.toSeqDom → Mat, (∀ c, B c ∈ G.lie) ∧ ‖B‖ ≤ 2 * β ∧
      (∀ c ∈ BlockFormDirichlet.retainedLayerBonds D'.toSeqDom (D'.toSeqDom.ef '' (Site.cast D'.size_eq_N0 '' (W' : Set (Site S.size)))),
        expU (Complex.I • B c) * layerData D'.toSeqDom ((U.extend 1).toConfig.cast D'.size_eq_N0) c = V'.toLayer D' c) ∧
      ∀ c, B c ≠ 0 → ∃ i, ∃ hi : i ≤ S.k, ∃ b' ∈ D'.layerBonds i hi, (S.cells i hi).centre b'.2 ∈ W' ∧ (S.cells i hi).centre (b'.2 + unit _ b'.1) ∈ W' ∧
        fieldAverage S hr i hi (U.extend Bg) b'.1 b'.2 ≠ V' i b'.1 b'.2 ∧ S.emb ((S.cells i hi).centre b'.2) = c.1.2.1 := by
  have hbl : ∀ {i} (hi : i ≤ S.k) (b' : Fin 4 × Site (S.cellNum i)), b' ∈ D'.layerBonds i hi → (S.cells i hi).centre b'.2 ∈ W' →
      (S.cells i hi).centre (b'.2 + unit _ b'.1) ∈ W' → S.bondCells hi b' ⊆ W' := fun hi b' h1 h2 h3 =>
    containsLayerBlocks_of_supportCollar hRM' hcol' _ hi b' h1 h2 h3
  set U₁ : Config N (SequenceAverages.N0 D'.toSeqDom) := (U.extend 1).toConfig.cast D'.size_eq_N0 with hU₁
  have hlay : ∀ {i} (hi : i ≤ S.k) (b' : Fin 4 × Site (S.cellNum i)) (h1 : b' ∈ D'.layerBonds i hi), (S.cells i hi).centre b'.2 ∈ W' →
      (S.cells i hi).centre (b'.2 + unit _ b'.1) ∈ W' → layerData D'.toSeqDom U₁ (D'.toLBond hi b' h1) =
        fieldAverage S hr i hi (U.extend Bg) b'.1 b'.2 := fun {i} hi b' h1 h2 h3 => by
    have hdom : U.extend 1 ∈ layerAvgDomain hr D' W' := fun l hl b₂ hb₂ h4 h5 =>
      extend_mem_fineAvgDomainOn_bondCells hr hG ha hac hUr 1 hl b₂ ((hbl hl b₂ hb₂ h4 h5).trans hW'W)
        ((D'.bondCells_subset_Ω_pred hRM' hl hb₂).trans (hΩ _))
    rw [fieldAverage_extend_congr hr U Bg 1 hi b' ((hbl hi b' h1 h2 h3).trans hW'W), hU₁, ← GField.toConfig_cast]
    exact layerData_toLBond hr hdom hi h1 h2 h3
  -- the function `B`
  have hr1 := hr.lt_one
  have hBex : ∀ c : LBond D'.toSeqDom, ∃ Y : Mat, Y ∈ G.lie ∧ ‖Y‖ ≤ 2 * β ∧
      (c ∈ BlockFormDirichlet.retainedLayerBonds D'.toSeqDom (D'.toSeqDom.ef '' (Site.cast D'.size_eq_N0 '' (W' : Set (Site S.size)))) →
        expU (Complex.I • Y) * layerData D'.toSeqDom U₁ c = V'.toLayer D' c) ∧
      (Y ≠ 0 → ∃ i, ∃ hi : i ≤ S.k, ∃ b' ∈ D'.layerBonds i hi, (S.cells i hi).centre b'.2 ∈ W' ∧ (S.cells i hi).centre (b'.2 + unit _ b'.1) ∈ W' ∧
        fieldAverage S hr i hi (U.extend Bg) b'.1 b'.2 ≠ V' i b'.1 b'.2 ∧ S.emb ((S.cells i hi).centre b'.2) = c.1.2.1) := by
    intro c
    obtain ⟨⟨i, b', hb'⟩, rfl⟩ := D'.layerBondEquiv.surjective c
    rw [layerBondEquiv_apply, toLBond_mem_retainedLayerBonds_iff]
    have hi : (i : ℕ) ≤ S.k := Fin.is_le i
    have hzero : (0 : Mat) ∈ G.lie := G.zero_mem_lie
    by_cases hret : (S.cells i hi).centre b'.2 ∈ W' ∧ (S.cells i hi).centre (b'.2 + unit _ b'.1) ∈ W'
    swap
    · exact ⟨0, hzero, by rw [norm_zero]; positivity, fun h => absurd h hret, fun h => absurd rfl h⟩
    have h1 := hlay hi b' hb' hret.1 hret.2
    by_cases heq : fieldAverage S hr i hi (U.extend Bg) b'.1 b'.2 = V' i b'.1 b'.2
    · refine ⟨0, hzero, by rw [norm_zero]; positivity, fun _ => ?_, fun h => absurd rfl h⟩
      rw [h1, heq, Data.toLayer_toLBond, smul_zero, show expU (0 : Mat) = 1 from Units.ext (by simp), one_mul]
    · set g : G.carrier := V' i b'.1 b'.2 * (fieldAverage S hr i hi (U.extend Bg) b'.1 b'.2)⁻¹ with hg
      have hgn : ‖((g : GLN) : Mat) - 1‖ ≤ β := by
        have h2 := LatticeKappa.norm_mul_inv_sub_one'' (g := (V' i b'.1 b'.2 : GLN)) (G.unitary _ (fieldAverage S hr i hi (U.extend Bg) b'.1 b'.2).2)
        refine (h2.trans (norm_sub_rev _ _)).trans_le (hdiff i hi b' hb' hret.1 hret.2)
      have hgr : ‖((g : GLN) : Mat) - 1‖ ≤ r := hgn.trans hβr
      refine ⟨(1 / Complex.I : ℂ) • LogM ((g : GLN) : Mat), hr.smul_logM_mem_lie g.2 hgr, ?_, fun _ => ?_, fun _ => ⟨i, hi, b', hb', hret.1, hret.2, heq, rfl⟩⟩
      · refine (hr.norm_smul_logM_le g.2 hgr).trans ?_
        have h3 : Real.pi / 2 ≤ 2 := by linarith only [Real.pi_le_four]
        exact mul_le_mul h3 hgn (norm_nonneg _) (by norm_num)
      · have h3 : expU (Complex.I • ((1 / Complex.I : ℂ) • LogM ((g : GLN) : Mat))) = (g : GLN) := Units.ext (by
          rw [expU_val, smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul, exp_LogM (hgr.trans_lt hr1)])
        rw [h3, h1, Data.toLayer_toLBond, hg]
        simp
  choose B hBlie hBn hBd hB0 using hBex
  have hBnorm : ‖B‖ ≤ 2 * β := (pi_norm_le_iff_of_nonneg (by positivity)).2 hBn
  exact ⟨B, hBlie, hBnorm, hBd, hB0⟩

/-- **Data near the averages of a regular field are regular** (Core, the proof of `prop:comparison`(ii), "the data `e^{iB}V`"):
there are `r₂ > 0` and `C₂`, depending on `L` and `G` only, such that data `V'` on the support `W'` of a second sequence which
differ from the averages of a field `U ∈ 𝔘_W(a)` by at most `β` on the bonds of its layers in `W'` are regular on `W'` with the
constant `C₂ ε`, if `2L²a ≤ ε`, `2β ≤ ε`, and `ε ≤ r₂`. -/
theorem exists_isRegularData_of_fieldAverage_close (hG : G.LieInput) (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ r₂ C₂ : ℝ, 0 < r₂ ∧ 1 ≤ C₂ ∧ ∀ {S : Scales}, S.L = L → ∀ {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
      {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'}, 2 * S.L ≤ R' * S.L ^ e' → (∀ i, D'.Ω i ⊆ D.Ω i) →
      ∀ {W : Finset (Site S.size)} {m : ℕ} {hm : m ≤ S.mT + S.k} {R₂ : ℕ} (W' : D'.Support m hm R₂), 1 ≤ m → 6 ≤ R₂ → W'.sites ⊆ W →
      ∀ {a : ℝ}, 0 ≤ a → ∀ {U : SupportField G W}, U ∈ plaqFields D W a → ∀ (Bg : GField G S.size) (V' : Data G S) {β : ℝ}, 0 ≤ β →
      (∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W'.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W'.sites →
        ‖((fieldAverage S hr i hi (U.extend Bg) b.1 b.2 : GLN) : Mat) - (V' i b.1 b.2 : GLN)‖ ≤ β) →
      ∀ {ε : ℝ}, 2 * ((S.L : ℝ) ^ 2 * a) ≤ ε → 2 * β ≤ ε → ε ≤ r₂ → IsRegularData hr D' W'.sites V' (C₂ * ε) := by
  by_cases hL : 3 ≤ L ∧ Odd L
  swap
  · exact ⟨1, 1, one_pos, le_rfl, fun {S} hS => absurd ⟨hS ▸ S.three_le_L, hS ▸ S.odd_L⟩ hL⟩
  obtain ⟨hL3, hLo⟩ := hL
  obtain ⟨c, hc, hReg⟩ := RetainedVariational.supported_regular_data_of_plaq G G.isClosed_mats ((L - 1) / 2) (by omega)
  obtain ⟨c', hc', hMem⟩ := RetainedVariational.layerData_mem G G.isClosed_mats ((L - 1) / 2) (by omega)
  obtain ⟨r₀, C, hr₀, hC, hMv⟩ := retained_background_moved_supported_regular G G.isClosed_mats L
  have hrg := regAvgSmallConst_pos G hr.pos hLo.pos
  have hav : regAvgSmallConst G r L ≤ avgDomainConst N r L := regAvgSmallConst_le_avgDomainConst G
  refine ⟨min (min c c') (min r₀ (min r (regAvgSmallConst G r L / C))), C, by have := hr.pos; positivity, by linarith only [hC], ?_⟩
  intro S hSL e e' he he' R R' _ _ D D' hRM' hΩ W m hm R₂ W' hm1 hR₂ hW'W a ha U hUr Bg V' β hβ hdiff ε hεa hεβ hεr
  subst hSL
  have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have hε : 0 ≤ ε := by linarith only [hβ, hεβ]
  have h1 := hεr.trans (min_le_left _ _)
  have h2 := hεr.trans (min_le_right _ _)
  have h3 := h2.trans (min_le_right _ _)
  have hLa : (S.L : ℝ) ^ 2 * a ≤ ε := by have : 0 ≤ (S.L : ℝ) ^ 2 * a := by positivity
                                         linarith only [this, hεa]
  have haL : a ≤ (S.L : ℝ) ^ 2 * a := le_mul_of_one_le_left ha hL1
  have hεC : C * ε ≤ regAvgSmallConst G r S.L := by
    have := (le_div_iff₀ (by linarith only [hC] : 0 < C)).1 (h3.trans (min_le_right _ _))
    rwa [mul_comm]
  have hεg : ε ≤ regAvgSmallConst G r S.L := (le_mul_of_one_le_left hε (by linarith only [hC])).trans hεC
  have hcol' : SupportCollar D'.toSeqDom (Site.cast D'.size_eq_N0 '' (W'.sites : Set (Site S.size))) :=
    W'.supportCollar ((by omega : 2 ≤ R₂).trans (Nat.le_mul_of_pos_right _ (pow_pos S.L_pos _)))
  obtain ⟨B, hBlie, hBn, hBd, -⟩ := exists_layerData_exponent hr hG (D := D) (D' := D') hRM' hcol' hΩ hW'W ha ((haL.trans hLa).trans hεg) hUr Bg V' hβ
    (by linarith only [hεβ, hβ, h3.trans (min_le_left _ _)]) hdiff
  set U₁ : Config N (SequenceAverages.N0 D'.toSeqDom) := (U.extend 1).toConfig.cast D'.size_eq_N0 with hU₁
  have hU₁G : LatticeKappa.IsGField G U₁ := by
    rw [hU₁, ← GField.toConfig_cast]
    exact GField.isGField_toConfig _
  have hpl := hs_plaq_extend_cast_le hG (D := D) (D' := D') hΩ hW'W ha hUr
  have hWW : D'.toSeqDom.ef ⁻¹' S.toTorus W'.sites = Site.cast D'.size_eq_N0 '' (W'.sites : Set (Site S.size)) := D'.ef_preimage_toTorus W'.sites
  have hreg := hReg D'.toSeqDom rfl _ hcol' hRM' U₁ hU₁G a ha (hLa.trans (h1.trans (min_le_left _ _))) hpl
  have hmem := hMem D'.toSeqDom rfl _ hcol' hRM' U₁ hU₁G a ha (hLa.trans (h1.trans (min_le_right _ _))) hpl
  have hwide : D'.toSeqDom.IsWide (S.toTorus W'.sites) := by
    exact RetainedSmallField.isWide_of_wideCollar D'.toSeqDom (W'.retainedSupportWideCollar (by omega : 5 < R₂)) le_rfl
  have hreg' : SupportedRegularData D'.toSeqDom (D'.toSeqDom.ef ⁻¹' S.toTorus W'.sites) (layerData D'.toSeqDom U₁) ε := by
    rw [hWW]
    exact fun j μ ν x hp hx => (hreg j μ ν x hp hx).trans hεa
  obtain ⟨hG', H⟩ := (hMv D'.toSeqDom rfl hRM' (S.toTorus W'.sites) hwide _ ε hε (h2.trans (min_le_left _ _)) hreg' hmem B (hBn.trans hεβ) hBlie)
  rw [hWW] at H
  -- data on all the bonds of the layers with the values `e^{iB}V`
  classical
  let V'' : Data G S := fun i μ y => if h : ∃ hi : i ≤ S.k, (μ, y) ∈ D'.layerBonds i hi then ⟨_, hG' (D'.toLBond h.1 (μ, y) h.2)⟩ else 1
  have hV'' : ∀ {i} (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) (hb : b ∈ D'.layerBonds i hi),
      (V'' i b.1 b.2 : GLN) = retainedBackgroundMovedData (layerData D'.toSeqDom U₁) B (D'.toLBond hi b hb) := fun {i} hi b hb => by
    simp only [V'']
    rw [dite_eq_left ⟨hi, hb⟩]
  have hlayer : V''.toLayer D' = retainedBackgroundMovedData (layerData D'.toSeqDom U₁) B := funext fun c => by
    obtain ⟨⟨i, b, hb⟩, rfl⟩ := D'.layerBondEquiv.surjective c
    rw [layerBondEquiv_apply, Data.toLayer_toLBond]
    exact hV'' _ b hb
  have h5 : IsRegularData hr D' W'.sites V'' (C * ε) := (W'.isRegularData_iff hr hm1 hRM' (hεC.trans hav)).2 (by rw [hlayer]; exact H)
  refine (isRegularData_congr_of_layerBonds hRM' W'.Ω_one_subset (W'.isUnion_grid_one hm1) fun i hi b hb hb1 hb2 => Subtype.ext ?_).1 h5
  rw [hV'' hi b hb]
  refine (hBd _ ((toLBond_mem_retainedLayerBonds_iff hi b hb).2 ⟨hb1, hb2⟩)).trans ?_
  rw [Data.toLayer_toLBond]

/-- **The averages of two critical fields in the axial gauge** (Core, `prop:comparison`, with
`lem:localised-background`(iii)): see the head of the file. -/
theorem exists_comparison_fieldAverage [ConnectedSpace G.carrier] (hG : G.LieInput) (hr : G.IsLogRadius r) (L mMin : ℕ) :
    ∃ (m₁ R₂ Q : ℕ) (a₀ β₀ δ C : ℝ), mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 2 * L ≤ R₂ ∧ 0 < a₀ ∧ 0 < β₀ ∧ 0 < δ ∧ 0 < C ∧
    ∀ {S : Scales}, S.L = L → 10 * S.L ^ m₁ < S.L ^ S.mT →
    ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} [NeZero R'] (D' : DomainSeq S e' he' R'),
      m₁ ≤ e' → Q ≤ e' → R₂ ≤ R' * S.L ^ (e' - m₁) → 2 * S.L ≤ R * S.L ^ e → (∀ i, D'.Ω i ⊆ D.Ω i) →
    ∀ {W : Finset (Site S.size)}, SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) →
    ∀ {hm₁ : m₁ ≤ S.mT + S.k} (W' : D'.Support m₁ hm₁ (R₂ + 1)), W'.sites ⊆ W →
    ∀ {ε₀ : ℝ} {V V' : Data G S} {U : SupportField G W} {U' : SupportField G W'.sites},
      IsCritical hr D W hG ε₀ V U → U ∈ regularFields D W hG a₀ → D.IsAxialGaugeOn W (TransportRule.mean S hr hG) hr V U →
      IsCritical hr D' W'.sites hG ε₀ V' U' → U' ∈ regularFields D' W'.sites hG a₀ → D'.IsAxialGaugeOn W'.sites (TransportRule.mean S hr hG) hr V' U' →
    ∀ {β : ℝ}, 0 ≤ β → β ≤ β₀ →
      (∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W'.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W'.sites →
        ‖((fieldAverage S hr i hi (U.extend V.background) b.1 b.2 : GLN) : Mat) - (V' i b.1 b.2 : GLN)‖ ≤ β) →
    ∀ {J : ℕ}, D'.Ω (J + 1) = ∅ → ∀ {n : ℕ} (hn : n ≤ S.k) (b : Fin 4 × Site (S.cellNum n)),
      (∀ x ∈ S.bondCells hn b, n ≤ D'.toDomSeq.sc x) →
      (∀ x ∈ S.bondCells hn b, (S.cells _ (D'.toDomSeq.sc_le x)).sites ((S.cells _ (D'.toDomSeq.sc_le x)).cubeOf x) ⊆ W'.sites) →
    ∀ d : ℝ, 0 ≤ d →
      (0 < d → ∀ x ∈ S.bondCells hn b, ∀ i (hi : i ≤ S.k), ∀ b' ∈ D'.layerBonds i hi, (S.cells i hi).centre b'.2 ∈ W'.sites →
        (S.cells i hi).centre (b'.2 + unit _ b'.1) ∈ W'.sites → fieldAverage S hr i hi (U.extend V.background) b'.1 b'.2 ≠ V' i b'.1 b'.2 →
        ∀ w, (S.cells _ (D'.toDomSeq.sc_le x)).cubeOf w = (S.cells _ (D'.toDomSeq.sc_le x)).cubeOf x →
          (d + 2) * (S.L : ℝ) ^ J ≤ dinf w ((S.cells i hi).centre b'.2)) →
      ‖(((fieldAverage S hr n hn (U'.extend V'.background) b.1 b.2 * (fieldAverage S hr n hn (U.extend V.background) b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤
        C * (Real.exp (-(δ / 2) * d) * β) := by
  by_cases hL : 3 ≤ L ∧ Odd L
  swap
  · exact ⟨max mMin 2, 2 * L, 0, 1, 1, 1, 1, le_max_left _ _, le_max_right _ _, le_rfl, one_pos, one_pos, one_pos, one_pos,
      fun {S} hS => absurd ⟨hS ▸ S.three_le_L, hS ▸ S.odd_L⟩ hL⟩
  obtain ⟨hL3, hLo⟩ := hL
  have hconn : IsConnected (G.carrier : Set GLN) := G.isConnected_carrier
  obtain ⟨m₁, R₁, R₂, a₀, εMax, -, rB, δ, ϱ, C, hm₁, hm₂, hR₁, hR₂, ha₀, hεMax, -, hrB, hδ, hC, H⟩ :=
    exists_comparison_averages (SeqDom.torus L hLo hL3) hG G.isClosed_mats hconn mMin
  obtain ⟨c, hc, hReg⟩ := RetainedVariational.supported_regular_data_of_plaq G G.isClosed_mats ((L - 1) / 2) (by omega)
  have hLp : (0 : ℝ) < (L : ℝ) ^ 2 := by have : (0 : ℝ) < L := by exact_mod_cast hLo.pos
                                         positivity
  have hrg := regAvgSmallConst_pos G hr.pos hLo.pos
  refine ⟨m₁, R₂, ⌈ϱ⌉₊, min (min a₀ (regAvgSmallConst G r L)) (min (c / L ^ 2) (εMax / (2 * L ^ 2))), min (r / 1) (rB / 2), δ, 2 * C, hm₁, hm₂, ?_,
    lt_min (lt_min ha₀ hrg) (by positivity), lt_min (by have := hr.pos; positivity) (by positivity), hδ, by positivity, ?_⟩
  · have h1 : L * (20 + 5 * R₁) + 6 ≤ R₂ := hR₂
    have h2 : L * 2 ≤ L * (20 + 5 * R₁) := Nat.mul_le_mul_left _ (by omega)
    omega
  intro S hSL hLarge e he R _ D e' he' R' _ D' hme hQe hRR hRM hΩ W hW hm₁k W' hW'W ε₀ V V' U U' hcU hUr hUax hcU' hUr' hUax' β hβ hββ hdiff
    J hJ n hn b hsc hblk d hd hdist
  subst hSL
  set a : ℝ := min (min a₀ (regAvgSmallConst G r S.L)) (min (c / S.L ^ 2) (εMax / (2 * S.L ^ 2))) with ha
  have ha0 : 0 < a := lt_min (lt_min ha₀ hrg) (by positivity)
  have haA : a ≤ a₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hac : a ≤ regAvgSmallConst G r S.L := (min_le_left _ _).trans (min_le_right _ _)
  have haL : (S.L : ℝ) ^ 2 * a ≤ c := by
    have := (le_div_iff₀ hLp).1 ((min_le_right _ _).trans (min_le_left _ _) : a ≤ c / S.L ^ 2)
    rwa [mul_comm]
  have haε : 2 * ((S.L : ℝ) ^ 2 * a) ≤ εMax := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * S.L ^ 2)).1 ((min_le_right _ _).trans (min_le_right _ _) : a ≤ εMax / (2 * S.L ^ 2))
    linarith only [this]
  -- the reblocked sequence
  set D'' := D'.reblock m₁ hme with hD''
  have hR2 : 2 * S.L ≤ R₂ := by
    have h1 : S.L * (20 + 5 * R₁) + 6 ≤ R₂ := hR₂
    have h2 : S.L * 2 ≤ S.L * (20 + 5 * R₁) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hRM'' : 2 * S.L ≤ R' * S.L ^ (e' - m₁) * S.L ^ m₁ := (hR2.trans hRR).trans (Nat.le_mul_of_pos_right _ (pow_pos S.L_pos _))
  have hRM' : 2 * S.L ≤ R' * S.L ^ e' := hRM''.trans_eq (DomainSeq.reblock_mul_pow S hme R')
  have hcol' : SupportCollar D'.toSeqDom (Site.cast D'.size_eq_N0 '' (W'.sites : Set (Site S.size))) :=
    W'.supportCollar (by
      have h1 : 1 ≤ S.L ^ m₁ := pow_pos S.L_pos _
      have h2 : 2 ≤ R₂ + 1 := by have := S.L_pos; omega
      exact h2.trans (Nat.le_mul_of_pos_right _ h1))
  have hcol'' : SupportCollar D''.toSeqDom (Site.cast D''.size_eq_N0 '' (W'.sites : Set (Site S.size))) := hcol'
  have hbl : ∀ {i} (hi : i ≤ S.k) (b' : Fin 4 × Site (S.cellNum i)), b' ∈ D'.layerBonds i hi → (S.cells i hi).centre b'.2 ∈ W'.sites →
      (S.cells i hi).centre (b'.2 + unit _ b'.1) ∈ W'.sites → S.bondCells hi b' ⊆ W'.sites := fun hi b' h1 h2 h3 =>
    containsLayerBlocks_of_supportCollar hRM' hcol' _ hi b' h1 h2 h3
  -- the averages of the first field at the layers of the second sequence
  set U₁ : Config N (SequenceAverages.N0 D''.toSeqDom) := (U.extend 1).toConfig.cast D''.size_eq_N0 with hU₁
  obtain ⟨B, hBlie, hBnorm, hBd, hB0⟩ := exists_layerData_exponent hr hG (D := D) (D' := D'') hRM'' hcol'' hΩ hW'W ha0.le hac hUr.1 V.background V' hβ
    (hββ.trans ((min_le_left _ _).trans_eq (div_one r))) hdiff
  have hBr : ‖B‖ ≤ rB := hBnorm.trans (by have := hββ.trans (min_le_right _ _); linarith only [this])
  -- the comparison on the torus
  have hWW : D''.toSeqDom.ef ⁻¹' S.toTorus W'.sites = Site.cast D''.size_eq_N0 '' (W'.sites : Set (Site S.size)) := D''.ef_preimage_toTorus W'.sites
  have hϱ : ϱ ≤ ((D''.toSeqDom.R * D''.toSeqDom.L ^ D''.toSeqDom.mM : ℕ) : ℝ) := by
    refine (Nat.le_ceil ϱ).trans (Nat.cast_le.2 ?_)
    show ⌈ϱ⌉₊ ≤ R' * S.L ^ (e' - m₁) * S.L ^ m₁
    rw [DomainSeq.reblock_mul_pow S hme R']
    exact (hQe.trans (Nat.lt_pow_self S.one_lt_L).le).trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne R')))
  have hsM : sp S.L S.k m₁ = WalkLocal.sM D''.toSeqDom 0 := by
    have h1 := natCast_pow_mul_sp S.L S.k m₁ 0
    rw [add_zero] at h1
    exact h1.symm
  have H₁ := H D.toSeqDom D''.toSeqDom rfl rfl rfl rfl rfl hRR hLarge hϱ (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) (S.toTorus W'.sites)
    ((W'.reblock hme).retainedSupportWideCollar (Nat.lt_succ_self R₂)) hW hRM (hsM ▸ Scales.exists_toTorus_eq_biUnion_cell _ W'.isUnion) (U.toSupported D.toSeqDom D.size_eq_N0)
    (retained_supported_regularField_mono hG _ _ _ haA ((supportedRegularField_toSupported_iff hG a U ha0.le).2 hUr)) hcU.2
  dsimp only at H₁
  rw [hWW] at H₁
  have hscv : supportedConfigValue D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) (U.toSupported D.toSeqDom D.size_eq_N0) = U₁ :=
    SupportField.supportedConfigValue_toSupported D.toSeqDom D.size_eq_N0 U
  have hU₁G : LatticeKappa.IsGField G U₁ := by
    rw [hU₁, ← GField.toConfig_cast]
    exact GField.isGField_toConfig _
  have hef : ∀ w : Site S.size, D''.toSeqDom.ef (w.cast D''.size_eq_N0) = S.emb w := fun w => by rw [D''.ef_eq_emb, Site.cast_symm_cast]
  have hdataReg : SupportedRegularData D''.toSeqDom (Site.cast D''.size_eq_N0 '' (W'.sites : Set (Site S.size))) (layerData D''.toSeqDom U₁) (2 * ((S.L : ℝ) ^ 2 * a)) := by
    exact hReg D''.toSeqDom rfl _ hcol'' hRM'' U₁ hU₁G a ha0.le haL (hs_plaq_extend_cast_le hG (D := D) (D' := D'') hΩ hW'W ha0.le hUr.1)
  have hX : supportedConfigValue D''.toSeqDom (Site.cast D''.size_eq_N0 '' (W'.sites : Set (Site S.size))) (U'.toSupported D''.toSeqDom D''.size_eq_N0) =
      (U'.extend 1).toConfig.cast D''.size_eq_N0 := SupportField.supportedConfigValue_toSupported D''.toSeqDom D''.size_eq_N0 U'
  have hfib := (toSupported_mem_supported_iff (D := D'') hr hRM'' hcol'' hG ha0.le hac U').2 ⟨hUr', hcU'.1.2⟩
  -- the axial gauge
  have hΩ1 : D.Ω 1 ⊆ W := fun y hy => supportCollar_iff.1 hW y y hy (by rw [dinf_self]; exact Nat.zero_le _)
  have hΩ1' : D'.Ω 1 ⊆ W'.sites := W'.Ω_one_subset
  have hax₁ : D''.IsAxialGauge (TransportRule.mean S hr hG) hr (U.extend 1) := by
    have h1 : D.IsAxialGauge (TransportRule.mean S hr hG) hr (U.extend 1) :=
      (isAxialGauge_congr hΩ1 fun _ hb => SupportField.extend_congr _ _ U hb).1 hUax
    intro x l hl
    refine h1 x l (hl.trans_le ?_)
    exact (D.toDomSeq.mem_iff x _).1 (D.mem_toDomSeq_Ω.2 (hΩ _ (Finset.mem_sdiff.1 (D''.mem_sdiff_sc x)).1))
  have hax₂ : D''.IsAxialGauge (TransportRule.mean S hr hG) hr (U'.extend 1) :=
    (isAxialGauge_congr (D := D'') hΩ1' fun _ hb => SupportField.extend_congr _ _ U' hb).1 hUax'
  have hch₁ : D''.MeanChains hr (U.extend 1) := meanChains_of_hasSmallPlaquettes ha0.le hac fun i h1 hik =>
    (HasSmallPlaquettes.of_mem_regularFields hG ha0.le hUr 1 hik ((D.Ω_anti h1).trans hΩ1)).of_Ω_subset (hΩ i)
  have hch₂ : D''.MeanChains hr (U'.extend 1) := meanChains_of_hasSmallPlaquettes ha0.le hac fun i h1 hik =>
    HasSmallPlaquettes.of_mem_regularFields (D := D'') hG ha0.le hUr' 1 hik ((D''.Ω_anti h1).trans hΩ1')
  have haxial : InAxialGauge D''.toSeqDom .mean U₁ (supportedConfigValue D''.toSeqDom (Site.cast D''.size_eq_N0 '' (W'.sites : Set (Site S.size)))
      (U'.toSupported D''.toSeqDom D''.size_eq_N0)) := by
    rw [hX]
    exact inAxialGauge_of_axialOnBlock _ _ _ (axialOnBlock_of_isAxialGauge_mean_of_meanChains hax₁ hch₁)
      (axialOnBlock_of_isAxialGauge_mean_of_meanChains hax₂ hch₂)
  have H₂ := H₁ (fun j x hx => by
      obtain ⟨w, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
      have h1 : S.emb w ∈ D''.toSeqDom.Ω j := (hef w) ▸ hx
      rw [D.ef_eq_emb, Site.cast_symm_cast]
      exact D.emb_mem_toSeqDom_Ω.2 (hΩ j (D''.emb_mem_toSeqDom_Ω.1 h1)))
    (fun x hx => Set.image_mono (Finset.coe_subset.2 hW'W) hx) (2 * ((S.L : ℝ) ^ 2 * a)) (by positivity) haε (by exact hscv ▸ hdataReg) B hBlie hBr
    (U'.toSupported D''.toSeqDom D''.size_eq_N0) (fun c hc => (hfib.1 c hc).trans (by
      refine (hBd c hc).symm.trans ?_
      rw [← hU₁, ← hscv]
      rfl)) (retained_supported_regularField_mono hG _ _ _ haA hfib.2) hcU'.2 (by exact hscv ▸ haxial)
  -- the averages of the two fields at the bond
  have hbW : S.bondCells hn b ⊆ W'.sites := fun x hx => hblk x hx (CubeGrid.mem_sites.2 rfl)
  have hbΩ : S.bondCells hn b ⊆ D'.Ω (n - 1) := fun x hx =>
    D'.Ω_anti ((Nat.sub_le n 1).trans (hsc x hx)) (Finset.mem_sdiff.1 (D'.mem_sdiff_sc x)).1
  have havU : averaged D''.toSeqDom U₁ n b.1 (b.2.cast (D''.cellNum_eq_nn hn)) = fieldAverage S hr n hn (U.extend V.background) b.1 b.2 := by
    rw [fieldAverage_extend_congr hr U V.background 1 hn b (hbW.trans hW'W), fieldAverage_apply_eq_Mpow_LogM_of_mem_bondCells S hr hn b
      (extend_mem_fineAvgDomainOn_bondCells hr hG ha0.le hac hUr.1 1 hn b (hbW.trans hW'W) (hbΩ.trans (hΩ _))), hU₁, ← GField.toConfig_cast]
    rfl
  have havU' : averaged D''.toSeqDom ((U'.extend 1).toConfig.cast D''.size_eq_N0) n b.1 (b.2.cast (D''.cellNum_eq_nn hn)) =
      fieldAverage S hr n hn (U'.extend V'.background) b.1 b.2 := by
    rw [fieldAverage_extend_congr hr U' V'.background 1 hn b hbW, fieldAverage_apply_eq_Mpow_LogM_of_mem_bondCells S hr hn b
      (extend_mem_fineAvgDomainOn_bondCells hr hG ha0.le hac hUr'.1 1 hn b hbW hbΩ), ← GField.toConfig_cast]
    rfl
  -- the determining blocks of the ends
  have hpt : ∀ x ∈ S.bondCells hn b, ∀ w : Site S.size, (S.cells n hn).cubeOf w = (S.cells n hn).cubeOf x →
      D''.toSeqDom.ef (w.cast D''.size_eq_N0) ∈ D''.toSeqDom.Δy (determiningBlockOfFine D''.toSeqDom (x.cast D''.size_eq_N0)).val := fun x hx w hw => by
    refine (D''.ef_mem_Δy_determiningBlockOfFine_iff w x).2 ?_
    have hdvd := S.cells_side_dvd_cells hn (D''.toDomSeq.sc_le x) (hsc x hx)
    rw [← CubeGrid.parent_cubeOf hdvd, hw, CubeGrid.parent_cubeOf hdvd]
  have hbN : ∀ (y : Site (S.cellNum n)), (S.cells n hn).centre y ∈ S.bondCells hn b → ∀ x ∈ RetainedUnit.blockN D''.toSeqDom n (y.cast (D''.cellNum_eq_nn hn)),
      D''.toSeqDom.ef x ∈ D''.toSeqDom.Δy (determiningBlockOfFine D''.toSeqDom (((S.cells n hn).centre y).cast D''.size_eq_N0)).val := fun y hy x hx => by
    obtain ⟨w, rfl⟩ := Site.cast_surjective D''.size_eq_N0 x
    refine hpt _ hy w (Eq.trans ?_ (CubeGrid.cubeOf_centre (g := S.cells n hn) y).symm)
    have h1 : dist (S.emb w) (S.emb ((S.cells n hn).centre y)) ≤ sp S.L S.k n / 2 := by
      rw [← D''.levelPoint_cast hn y, ← hef w]
      exact hx
    exact CubeGrid.mem_sites.1 ((S.emb_mem_cell_centre_iff (he := by omega)).1 (Metric.mem_closedBall.2 h1))
  have hxl := S.centre_mem_bondCells_left hn b
  have hxr := S.centre_mem_bondCells_right hn b
  have htwo : ∀ x ∈ twoBlocks D''.toSeqDom (determiningBlockOfFine D''.toSeqDom (((S.cells n hn).centre b.2).cast D''.size_eq_N0))
      (determiningBlockOfFine D''.toSeqDom (((S.cells n hn).centre (b.2 + unit _ b.1)).cast D''.size_eq_N0)),
      ∃ x₁ ∈ S.bondCells hn b, ∃ w : Site S.size, x = w.cast D''.size_eq_N0 ∧
        (S.cells _ (D'.toDomSeq.sc_le x₁)).cubeOf w = (S.cells _ (D'.toDomSeq.sc_le x₁)).cubeOf x₁ := fun x hx => by
    obtain ⟨w, rfl⟩ := Site.cast_surjective D''.size_eq_N0 x
    rcases hx with hx | hx
    · exact ⟨_, hxl, w, rfl, (D''.ef_mem_Δy_determiningBlockOfFine_iff w _).1 hx⟩
    · exact ⟨_, hxr, w, rfl, (D''.ef_mem_Δy_determiningBlockOfFine_iff w _).1 hx⟩
  have H₃ := H₂ n _ _ b.1 (b.2.cast (D''.cellNum_eq_nn hn)) ((hsc _ hxl).trans_eq (D''.determiningBlockOfFine_scale _).symm)
    ((hsc _ hxr).trans_eq (D''.determiningBlockOfFine_scale _).symm)
    (fun x hx => by
      obtain ⟨x₁, hx₁, w, rfl, hw⟩ := htwo x hx
      exact Site.cast_mem_image_cast.2 (hblk x₁ hx₁ (CubeGrid.mem_sites.2 hw)))
    (hbN b.2 hxl) (fun x hx => hbN _ hxr x ((congrArg (fun t => x ∈ RetainedUnit.blockN D''.toSeqDom n t) (Site.cast_add_unit (D''.cellNum_eq_nn hn) b.2 b.1)).mpr hx)) d hd
    (fun x hx c hc => by
      obtain rfl | hd0 := hd.eq_or_lt
      · exact D''.toSeqDom.dF_nonneg _ _
      obtain ⟨x₁, hx₁, w, rfl, hw⟩ := htwo x hx
      obtain ⟨i, hi, b', hb', h1, h2, h3, h4⟩ := hB0 c hc
      have h5 := (hdist hd0 x₁ hx₁ i hi b' hb' h1 h2 h3 w hw).trans (D''.dinf_le_mul_dF hJ w _)
      have h6 : BlockFormDirichlet.LayerBump.initialFine D''.toSeqDom c = ((S.cells i hi).centre b'.2).cast D''.size_eq_N0 :=
        emb_injective D''.toSeqDom.Lpos (SequenceAverages.N0_eq D''.toSeqDom) ((BlockFormDirichlet.LayerBump.ef_initialFine _ c).trans (h4.symm.trans (hef _).symm))
      rw [mul_comm] at h5
      have h7 := le_of_mul_le_mul_left h5 (pow_pos (by exact_mod_cast S.L_pos) J)
      have h8 := D''.toSeqDom.dF_triangle (w.cast D''.size_eq_N0) (SmallFieldBlocks.bc D''.toSeqDom.toDomSeq (w.cast D''.size_eq_N0))
        (((S.cells i hi).centre b'.2).cast D''.size_eq_N0)
      have h9 := SFBounds.dF_bc_le D''.toSeqDom (w.cast D''.size_eq_N0)
      rw [h6]
      linarith only [h7, h8, h9])
  rw [hX, havU'] at H₃
  have H₄ : ‖(((fieldAverage S hr n hn (U'.extend V'.background) b.1 b.2 * (fieldAverage S hr n hn (U.extend V.background) b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤
      C * (Real.exp (-(δ / 2) * d) * ‖B‖) := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, ← havU, ← hscv]
    exact H₃
  refine H₄.trans ?_
  have h1 : C * (Real.exp (-(δ / 2) * d) * ‖B‖) ≤ C * (Real.exp (-(δ / 2) * d) * (2 * β)) := by gcongr
  linarith only [h1]

end Comparison

end DomainSeq

end WilsonLoop

end CoreLean
