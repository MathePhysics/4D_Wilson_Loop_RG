module

public import CoreLean.WilsonLoop.Core.LayerCubes
public import CoreLean.WilsonLoop.Core.LayerRows
public import CoreLean.WilsonLoop.Core.PairSpaceUpstreamBridge
public import CoreLean.WilsonLoop.Core.StepFieldBlock
public import CoreLean.WilsonLoop.Core.ParameterFamilyFields
public import CoreLean.WilsonLoop.Core.WallGraph
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.Separated

/-!
# The field with parameters on the old sequence of a step

The field of the fluctuation with parameters of Core `prop:parameter-field` lives on the old
sequence of a step, with the block size `M_w` of the walks, and its parameters on the cubes of the
grid `π_n` of the step.  This file compares the two grids and the bonds of `T^{(n)}`, for a general
old sequence (Core `def:step-setting`: `Ω_1 ⊃ ⋯ ⊃ Ω_n`, `Ω_{n+1} = ∅`), and derives from Core
`prop:parameter-field` and `lem:step-field`(i) the properties of the field with parameters at the
constraint field `𝔟 = a_n⁻¹B'` of a selection `E` of bonds of `T^{(n)}`
(`Lattices.SeqDom.localisationRows`), in the units of the step.

## Main definitions

* `StepLocalisationGrid` compares the cells, sites, walls and the bonds of the layer `n` of the two
  grids.
* `ParameterFieldData` supplies the families with the conclusions of Core `prop:parameter-field`
  (`ParameterFamilies`) and an admissible quadruple on a sequence.
* `LocalisationChart` is a grid with such data and a selection `E` of bonds of `T^{(n)}`;
  `LocalisationChart.field` is the difference of the two solutions in the units of the step.

## Main statements

* `LocalisationChart.differentiableAt_field`: the holomorphy in the parameters and the form
  (Core `lem:step-field`(i)).
* `LocalisationChart.yNorm_increment_le`: the bound `eq:step-field-block` of Core
  `lem:step-field`(i), with its decay `ω_M^{max(0, n - j - 1)}`.
* `LocalisationChart.vectorBlockSpacing_mul_norm_increment_le`,
  `LocalisationChart.vectorBlockSpacing_sq_mul_norm_Dfw_increment_le`: the bounds of the field and
  of its covariant differences in the units of the layers, without the decay, and
  `LocalisationChart.vectorBlockSpacing_mul_norm_field_apply_le` in the units of the step.
* `LocalisationChart.field_eq_zero`, `LocalisationChart.field_eq_of_mem_component`,
  `LocalisationChart.field_eq_of_eqOn`: the support, the locality on the wall components and the
  dependence on `E` only (Core `prop:parameter-field`(iii), (iv); [WL]
  `sec:localisation-expansion` (b)).
* `LocalisationChart.field_eq_of_eqOn_zSigma`: the field reads the form at the rows which begin in
  `Z(σ)` only, for the parameter cubes `σ` of the support (`LocalisationChart.centresIn`).

## Implementation notes

Use `PFMono` before splitting a region. The component is its own reachable set, so
`splitBy_reach` supplies the separation hypothesis of `PFConclusions`(iv).  The bound of
`lem:step-field`(i) at a point of the scale `j` carries the factor `ω_M^{max(0, n - j - 1)} ≤ 1`,
`ω_M = exp(-½ δ₅ R_w M_w)` with the separation product `R_w M_w` of the old sequence at the block
size `M_w` of the walks; on a step of a sequence of domains it is `R M ≥ 27 M`, `27 M` on the steps
of a label (`StepLocalisationGrid.exp_neg_separation_le`);
it is used in the units `a_j` of the layer of the point, which on a full sequence are those of the
step (`StepLocalisationChart`).  Changing units multiplies the field by `a_n`.

## References

* Core `def:step-setting`, `def:parameter-operators`, `prop:parameter-field`(iii)–(v),
  `lem:step-field`(i), `eq:parameter-step-field`, `eq:step-field-block`.
* [WL] `sec:localisation-expansion`, `eq:localised-h-bound`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies
  PartitionUnity MultiscaleAverages Cubes CubeGrid

variable {N : ℕ} [NeZero N] {S : Scales} {e : ℕ} {G : GaugeGroup N} {n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Coarse" => Form1 N (S.cellNum n)
local notation "Fine" T:max => Form1 N (SequenceAverages.N0 T)
local notation "TorOf" T:max => Tor (ellT (SeqDom.L T) (SeqDom.mT T))

/-- The comparison of a grid `g` of cubes of the fine lattice, whose cubes are unions of the
parameter cubes of side `L^e a_n` (in the source, `g` is the localisation grid `π_n`), with the
grid of the old sequence of a step (Core `def:grids`, `def:step-setting`,
`def:parameter-operators`, [WL] `sec:localisation-expansion`).  The exponent `e` is that of the
parameter cubes, `M = L^e`.  Each parameter cube lies in one cube of `g`, and a wall step goes to
equal or adjacent cubes of `g`. -/
structure StepLocalisationGrid (S : Scales) (e : ℕ) {n : ℕ} (hn : n ≤ S.k)
    (g : CubeGrid S.size) where
  /-- The old sequence on the torus with the block size of the walks, `M_w`. -/
  T : SeqDom
  /-- The old sequence has no domain above the order `n` (Core `def:step-setting`). -/
  Ω_succ : T.Ω (n + 1) = ∅
  /-- The common scale factor `L`. -/
  L_eq : T.L = S.L
  /-- The fine lattice of the step has side `N₀`. -/
  size_eq : S.size = SequenceAverages.N0 T
  /-- The side of `T⁽ⁿ⁾` is the number of cells of order `n` per direction. -/
  layer_eq : nn (hS T) T.mT T.k n = S.cellNum n
  /-- The grid `π_n` of side `M a_n` fits in the torus. -/
  hmn : e + n ≤ T.mT + T.k
  /-- The finite set of centres of `π_n`. -/
  cells : Finset (TorOf T)
  /-- With `Y_c = ∅`, every cube of `π_n` carries a parameter. -/
  centres : (cells : Set _) = paramCubes (S := T) e n ∅
  /-- Read a torus centre as a step cube index. Values away from centres are unused. -/
  index : TorOf T → g.Idx
  /-- A fine site lies in the same cube in both grids. -/
  fine : ∀ c ∈ cells, ∀ x, T.ef x ∈ cell (piSide (S := T) e n) c →
    index c = g.cubeOf (x.cast size_eq.symm)
  /-- The first end of a bond of the layer `n` lies in the cube of its site of `T⁽ⁿ⁾`. -/
  coarse : ∀ c ∈ cells, ∀ b : LBond T, b.scale = n →
    b.val.2.1 ∈ cell (piSide (S := T) e n) c →
    index c = S.pointCube n hn g (b.levelBond layer_eq).2
  /-- A wall step projects to equality or wall adjacency in the step grid. -/
  wall : ∀ c d, StepIn (ellT T.L T.mT) (piSide (S := T) e n) cells c d →
    index c = index d ∨ (wallGraph (ZMod g.num)).Adj (index c) (index d)

/-- The input to Core `lem:step-field` with empty centre, block exponent `m`, order `n`
and parameter radius `exp κ`: the families of the operators with parameters (`ParameterFamilies`)
and an admissible quadruple on the torus. -/
structure ParameterFieldData (T : SeqDom) (hG : G.LieInput) (m n : ℕ) (κ : ℝ) extends
    ParameterFamilies T hG m n κ where
  /-- The reference configuration `U` of the quadruple. -/
  U : Config N (SequenceAverages.N0 T)
  /-- The coordinates `(A′, K, ψ, p)` of the moved quadruple. -/
  v : Fine T × Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) × Fine T
  /-- The four coordinates have values in `𝔤^c`. -/
  lie : LieCQuad (S := T) G v
  /-- The two-form `K` is antisymmetric. -/
  skew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x
  /-- The moved quadruple is admissible for `𝔔_X` on the torus. -/
  adm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) G ccube cE RX γ β)
    Set.univ (Quad.move U v)

/-- **A chart of the field with parameters of a step** (Core `prop:parameter-field`,
`lem:step-field`, the proof of `lem:remainder-local`, "The parameters"): the comparison of the grids
(`StepLocalisationGrid`), the families of the operators with parameters with an admissible
quadruple (`ParameterFieldData`), and, as a parameter, the selection `E` of the bonds of
`T^{(n)}` on which the constraint field `𝔟 = a_n⁻¹B'` is placed
(`Lattices.SeqDom.localisationRows`). -/
structure LocalisationChart (S : Scales) (e : ℕ) {n : ℕ} (hn : n ≤ S.k) (g : CubeGrid S.size)
    (hG : G.LieInput) (κ : ℝ) (E : Finset (Fin 4 × Site (S.cellNum n))) extends
    StepLocalisationGrid S e hn g, ParameterFieldData T hG e n κ

namespace LocalisationChart

variable {hn : n ≤ S.k} {g : CubeGrid S.size} {hG : G.LieInput} {κ ε CH : ℝ}
  {E : Finset (Fin 4 × Site (S.cellNum n))} (D : LocalisationChart S e hn g hG κ E)
  (hradius : Real.exp (112 * κ) * (Real.sqrt N * ε) ≤ D.c₁₂)
  (hbound : 4 * D.C₁₉ * D.T.toContSeq.c1 (1 / 2) (D.θ / 2) *
    Real.exp (112 * κ) * Real.sqrt N ≤ CH)

local notation "Idx" => g.Idx
local notation "Z" A:max => ZSigma D.hD e n ∅ A
local notation "rows" => D.T.localisationRows hG D.layer_eq E
local notation "Φ" => Quad.move (S := D.T) D.U D.v

/-- The field of Core `prop:parameter-field` on a set of centres, with the parameters and
rows read on the step grid. -/
def solution (A : Finset (TorOf D.T)) (s : Idx → ℂ) (B : Coarse) :=
  D.toParameterFamilies.solution ∅ A (fun c ↦ s (D.index c)) Φ (rows B)

/-- The difference of the two solutions for the supplied families and quadruple, in step
units (Core `eq:parameter-step-field`): `a_n (𝓗_n(s; 𝔟) - 𝓗_n(s; 0))` with `𝔟 = a_n⁻¹B'` on the
bonds of `E` in the layer `n`. -/
def field (s : Idx → ℂ) (B : Coarse) : Form1 N S.size :=
  Form1.cast D.size_eq.symm ((sp D.T.L D.T.k n : ℂ) •
    ((D.solution D.cells s B).val - (D.solution D.cells s 0).val))

include hradius in
private theorem small {B : Coarse} (hB : ‖B‖ < ε) (A : Finset (TorOf D.T)) :
    Real.exp (112 * κ) * retainedTripleSetLayerNorm (Z A) (fun _ ↦ 1)
      (rowsOf (Z A) (rows B)) ≤ D.c₁₂ := by
  apply le_trans _ hradius
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hB.le (Real.sqrt_nonneg _))
  refine (retainedTripleSetLayerNorm_le _ _ _ (by positivity)).2 fun c ↦ ?_
  simpa only [rowsOf, retainedAverageLayerWeight, neg_neg, Real.rpow_one, one_mul] using
    ac_mul_norm_localisationRows_le hG D.layer_eq E B c.val

local notation "Γ" => wallGraph (ZMod (g.num))
local notation "box" => cell (piSide (S := D.T) e n)

/-- **The centres of the parameter cubes in a set `A` of cubes of the step grid**: the parameter
cubes `σ` which parameters supported in `A` carry (Core `prop:parameter-field`(iv)). -/
def centresIn (A : Finset Idx) : Finset (TorOf D.T) :=
  finT (Finset.univ.filter fun c : D.cells ↦ D.index c ∈ A)

/-- A centre lies in `centresIn A` iff it is the centre of a parameter cube of the chart whose
cube of the step grid lies in `A`. -/
@[simp]
theorem mem_centresIn {A : Finset Idx} {c : TorOf D.T} :
    c ∈ D.centresIn A ↔ c ∈ D.cells ∧ D.index c ∈ A := by
  by_cases hc : c ∈ D.cells
  · rw [centresIn, mem_finT _ (⟨c, hc⟩ : D.cells)]
    simp [hc]
  · exact iff_of_false (fun h ↦ hc (finT_sub _ h)) (fun h ↦ hc h.1)

private def region (A : Finset Idx) : Set (TorOf D.T) :=
  ⋃ c ∈ D.centresIn A, box c

private theorem mem_region (A : Finset Idx) (x : Site (SequenceAverages.N0 D.T)) :
    D.T.ef x ∈ D.region A ↔ g.cubeOf (x.cast D.size_eq.symm) ∈ A := by
  simp only [region, Set.mem_iUnion, D.mem_centresIn]
  constructor
  · rintro ⟨c, ⟨hc, hi⟩, hx⟩
    rwa [← D.fine c hc x hx]
  · intro hi
    obtain ⟨c, hc, hx⟩ := cells_cover (RetainedSmallField.gridSide_pos D.T e n) (D.T.ef x)
    have hc' : c ∈ D.cells := D.centres.superset ⟨hc, fun h ↦ h hx⟩
    exact ⟨c, ⟨hc', (D.fine c hc' x hx).symm ▸ hi⟩, hx⟩

/-- **The sites of `Y(σ)` for the centres in `A` are those in the cubes of `A`.** -/
theorem mem_ySigma_centresIn_iff {A : Finset Idx} {x : Site (SequenceAverages.N0 D.T)} :
    x ∈ YSigma (S := D.T) e n ∅ (D.centresIn A) ↔ g.cubeOf (x.cast D.size_eq.symm) ∈ A := by
  rw [YSigma, Set.mem_preimage, Set.empty_union]
  exact D.mem_region A x

/-- A wall component is exactly the region reached from its cells (Core
`prop:parameter-field`(iv)). Use these cells as the centre in `splitBy_reach`. -/
private theorem split {A Y : Finset Idx} (hY : Y ∈ ((Γ).componentsIn A).parts) :
    SplitBy (hD := D.hD) (RW := D.RW) (YSigma (S := D.T) e n ∅ (D.centresIn A))
      (D.T.ef ⁻¹' D.region Y) := by
  let cs := fun W ↦ (D.centresIn W : Set (TorOf D.T))
  have sub (W) : cs W ⊆ D.cells := fun _ hc ↦ finT_sub _ hc
  have lat (W) : cs W ⊆ Lat (ellT D.T.L D.T.mT) (piSide (S := D.T) e n) :=
    fun c hc ↦ (show c ∈ paramCubes (S := D.T) e n ∅ by
      rw [← D.centres]; exact sub W hc).1
  have hsub : cs Y ⊆ cs A := fun c hc ↦ (D.mem_centresIn).2
    ⟨sub Y hc, ((Γ).componentsIn A).le hY (D.mem_centresIn.1 hc).2⟩
  have hr : reachCells (S := D.T) e n (cs Y) (cs A) = cs Y := by
    unfold reachCells
    rw [Set.union_eq_self_of_subset_left hsub]
    ext c
    refine ⟨?_, fun hc ↦ ⟨c, hc, .refl⟩⟩
    rintro ⟨d, hd, hp⟩
    induction hp with
    | refl => exact hd
    | @tail u v _ huv ih =>
      have hu := (D.mem_centresIn.1 ih).2
      have hv := (D.mem_centresIn.1 huv.2.1).2
      refine D.mem_centresIn.2 ⟨sub A huv.2.1, ?_⟩
      rcases D.wall u v (huv.mono (sub A)) with he | he
      · rwa [← he]
      · by_contra h
        exact (SimpleGraph.separated_sdiff_of_mem_parts hY le_rfl _ hu _
          (Finset.mem_sdiff.mpr ⟨hv, h⟩)).2 he
  have hreg : D.region Y ⊆ D.region A :=
    Set.iUnion₂_subset fun c hc ↦ Set.subset_iUnion₂_of_subset c (hsub hc) Set.Subset.rfl
  have hs := splitBy_reach (hD := D.hD) (RW := D.RW) D.hmn (lat Y) (lat A)
    (Yc := D.region Y) rfl
  unfold Y0Set at hs
  rw [hr] at hs
  change SplitBy (hD := D.hD) (RW := D.RW) (D.T.ef ⁻¹' (D.region Y ∪ D.region A))
    (D.T.ef ⁻¹' D.region Y) at hs
  rw [Set.union_eq_self_of_subset_left hreg] at hs
  rw [YSigma, Set.empty_union]
  exact hs

variable {s t : g.Idx → ℂ} {B B' : Form1 N (S.cellNum n)}
  {A Y : Finset g.Idx}

include hradius in
private theorem restrict (hs : ‖s‖ < Real.exp κ) (hB : ‖B‖ < ε)
    (hsA : ∀ i ∉ A, s i = 0) :
    (D.solution D.cells s B).val = (D.solution (D.centresIn A) s B).val :=
  D.mono ∅ D.cells D.centres.subset D.U D.v D.lie D.skew (D.adm.mono (Set.subset_univ _))
    (rows B) (localisationRows_mem _ _ _ _) (fun a _ ↦ D.small hradius hB a)
    (Finset.univ.filter fun c : D.cells ↦ D.index c ∈ A) (fun c ↦ s (D.index c))
    (fun _ ↦ (norm_le_pi_norm _ _).trans_lt hs)
    (fun _ hc ↦ hsA _ fun h ↦ hc (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))

include hradius in
private theorem vanishes (hs : ‖s‖ < Real.exp κ) (hB : ‖B‖ < ε)
    (hsA : ∀ i ∉ A, s i = 0) (μ : Fin 4) (x : Site (SequenceAverages.N0 D.T))
    (hx : g.cubeOf (x.cast D.size_eq.symm) ∉ A) :
    (D.solution D.cells s B).val μ x = 0 := by
  rw [D.restrict hradius hs hB hsA]
  by_contra h
  obtain ⟨q, -, hq, y, hy, he⟩ := space_ne_zero_mem (D.solution _ s B) h
  apply hx
  rw [← D.mem_region, ← he]
  exact (hq (WalkFamilies.enl_mono q (by norm_num : 4 ≤ 9) hy)).resolve_left (by simp)

include hradius in
private theorem agree (hs : ‖s‖ < Real.exp κ) (ht : ‖t‖ < Real.exp κ)
    (hB : ‖B‖ < ε) (hB' : ‖B'‖ < ε) (hsA : ∀ i ∉ A, s i = 0)
    (htA : ∀ i ∉ A, t i = 0) (hY : Y ∈ ((Γ).componentsIn A).parts)
    (hst : ∀ i ∈ Y, s i = t i)
    (hBB : ∀ μ y, S.pointCube n hn g y ∈ Y → B μ y = B' μ y)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 D.T))
    (hx : g.cubeOf (x.cast D.size_eq.symm) ∈ Y) :
    (D.solution D.cells s B).val μ x = (D.solution D.cells t B').val μ x := by
  rw [D.restrict hradius hs hB hsA, D.restrict hradius ht hB' htA]
  let a := D.centresIn A
  have ha : (a : Set _) ⊆ paramCubes (S := D.T) e n ∅ :=
    (Finset.coe_subset.mpr (finT_sub _)).trans D.centres.subset
  have hadm := D.adm.mono (Set.subset_univ (YSigma (S := D.T) e n ∅ a))
  have hloc := (D.pf ∅ a ha D.U (fun c ↦ s (D.index c)) D.v D.lie D.skew hadm
    (fun _ ↦ (norm_le_pi_norm _ _).trans_lt hs)).2.2.2.1
  have he : formP (S := D.T) (D.region Y) (D.solution a t B').val =
      formP (D.region Y) (D.solution a s B).val := by
    refine hloc (D.region Y) D.U (fun c ↦ t (D.index c)) D.v D.lie D.skew hadm
      (fun _ ↦ (norm_le_pi_norm _ _).trans_lt ht) (D.split hY)
      ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩ ?_
      _ _ (fun c ↦ localisationRows_mem _ _ _ B c.val)
      (fun c ↦ localisationRows_mem _ _ _ B' c.val)
      (D.small hradius hB a) (D.small hradius hB' a) ?_
    · rintro c _ ⟨z, hz, hzc⟩
      unfold extendParam
      split
      · next hc =>
        exact hst _ (by rw [D.fine c (finT_sub _ hc) z hzc]; exact (D.mem_region _ _).1 hz)
      · rfl
    · funext b
      unfold rowP rowsOf
      split
      · next hb =>
        obtain ⟨c, hc, hbc⟩ := Set.mem_iUnion₂.mp hb
        obtain ⟨hcell, hi⟩ := D.mem_centresIn.mp hc
        exact localisationRows_apply_congr fun hr ↦
          hBB _ _ (D.coarse c hcell b.val hr.1 hbc ▸ hi)
      · rfl
  simpa only [formP, ite_eq_left ((D.mem_region Y x).2 hx)] using
    congrFun (congrFun he.symm μ) x

local notation "W" => (Idx → ℂ) × Coarse
local notation "a" => sp D.T.L D.T.k n

include hradius in
/-- Core `lem:step-field`(i) at the data of the chart: the holomorphy of
`𝓗° = 𝓗_n(s; 𝔟) - 𝓗_n(s; 0)` in the parameters and the form, and the bound
`eq:step-field-block`, with `‖𝔟‖_{∞,(-1)} ≤ √N ‖B'‖`. -/
private theorem stepField (hs : ‖s‖ < Real.exp κ) (hB : ‖B‖ < ε) :
    AnalyticAt ℂ (fun w : W ↦ D.solution D.cells (s + w.1) (B + w.2) -
      D.solution D.cells (s + w.1) 0) 0 ∧
    ∀ y, yNorm (Φ).U D.β ((D.solution D.cells s B).val - (D.solution D.cells s 0).val) y ≤
      1 / 5 * (20 * D.C₁₉ * D.T.toContSeq.c1 (1 / 2) (D.θ / 2) * Real.exp (112 * κ) *
        (Real.sqrt N * ‖B‖)) *
        Real.exp (-(1 / 2 * (D.θ / 2) * ((D.T.R * D.T.L ^ D.T.mM : ℕ) : ℝ))) ^
          (n - D.T.toDomSeq.sc y.1 - 1) := by
  have hL := D.hL
  have hR := D.hR
  have h := step_field_i hG (D.pf ∅) D.hC (by omega) (by omega) D.hθ D.hr
    D.cells D.centres.subset D.U (fun c ↦ s (D.index c)) D.v D.lie D.skew
    (D.adm.mono (Set.subset_univ _)) (fun _ ↦ (norm_le_pi_norm _ _).trans_lt hs)
    _ (fun c ↦ localisationRows_mem _ _ _ B c.val) (D.small hradius hB D.cells)
    (fun _ hc ↦ scale_eq_and_sc_eq_of_localisationRows_ne_zero D.Ω_succ hc)
    (Bb := Real.sqrt N * ‖B‖) (by positivity)
    (fun c ↦ ac_mul_norm_localisationRows_le _ _ _ B c.val)
  refine ⟨?_, fun y ↦ ?_⟩
  · let τ : W →L[ℂ] (D.cells → ℂ) := ContinuousLinearMap.pi fun c ↦
      (ContinuousLinearMap.proj (D.index c)).comp (ContinuousLinearMap.fst ℂ _ _)
    let χ : W →L[ℂ] (retainedTripleSetRows (S := D.T) (Z D.cells) → Mat) :=
      ContinuousLinearMap.pi fun c ↦ (ContinuousLinearMap.proj c.val).comp
        ((rows).comp (ContinuousLinearMap.snd ℂ _ _))
    have hd := h.2.1 W τ 0 χ (by simpa using fun _ : W ↦ D.lie)
      (by simpa using fun _ : W ↦ D.skew)
    simpa only [solution, map_add, map_zero, zero_apply, add_zero] using! hd
  · unfold solution
    rw [map_zero]
    exact yNorm_paramField_sub_le hG (D.pf ∅) D.hC (by omega) D.hθ D.hr D.cells D.centres.subset
      D.U (fun c ↦ s (D.index c)) D.v D.lie D.skew (D.adm.mono (Set.subset_univ _))
      (fun _ ↦ (norm_le_pi_norm _ _).trans_lt hs) _ (fun c ↦ localisationRows_mem _ _ _ B c.val)
      (D.small hradius hB D.cells)
      (fun _ hc ↦ scale_eq_and_sc_eq_of_localisationRows_ne_zero D.Ω_succ hc)
      (Bb := Real.sqrt N * ‖B‖) (by positivity)
      (fun c ↦ ac_mul_norm_localisationRows_le _ _ _ B c.val) y

include hradius in
/-- **The bound `eq:step-field-block` of the field** (Core `lem:step-field`(i)): at a block
point `y` of the scale `j`, `‖𝓗°‖_y ≤ ⅕ η ω_M^{max(0, n - j - 1)}` with
`η = 20 C₁₉ c₁(½, δ₅) e^{112κ} √N ‖B'‖` (`‖𝔟‖_{∞,(-1)} ≤ √N ‖B'‖`) and
`ω_M = exp(-½ δ₅ R_w M_w)`, `R_w M_w` the separation product of the old sequence at the block size
`M_w` of the walks.  On a step of a sequence of domains of separation `R ≥ 27` it is `R M ≥ 27 M`,
so the factor is at most the `ω_M = exp(-(27/2) δ₅ M)` of `eq:parameter-step-field`
(`StepLocalisationGrid.exp_neg_separation_le`), with equality on the steps of a label, where
`R M = 27 M` (`Label.localisationGrid_separation`).  The natural-number subtraction is the
`max(0, ·)`. -/
theorem yNorm_increment_le (hs : ‖s‖ < Real.exp κ) (hB : ‖B‖ < ε) :
    ∀ y, yNorm (Φ).U D.β ((D.solution D.cells s B).val - (D.solution D.cells s 0).val) y ≤
      1 / 5 * (20 * D.C₁₉ * D.T.toContSeq.c1 (1 / 2) (D.θ / 2) * Real.exp (112 * κ) *
        (Real.sqrt N * ‖B‖)) *
        Real.exp (-(1 / 2 * (D.θ / 2) * ((D.T.R * D.T.L ^ D.T.mM : ℕ) : ℝ))) ^
          (n - D.T.toDomSeq.sc y.1 - 1) :=
  (D.stepField hradius hs hB).2

include hradius in
/-- **The field is holomorphic in the parameters and the form** (Core `lem:step-field`(i)). -/
theorem differentiableAt_field (hs : ‖s‖ < Real.exp κ) (hB : ‖B‖ < ε) :
    DifferentiableAt ℂ (fun p : W ↦ D.field p.1 p.2) (s, B) := by
  have hf := (D.stepField hradius hs hB).1
  have hg := (retainedTripleFineSpace hG (Z D.cells)).subtypeL.differentiableAt.comp
    (0 : W) hf.differentiableAt
  rw [← sub_self (s, B)] at hg
  have ht := hg.comp (f := fun p : W ↦ p - (s, B)) (s, B)
    (differentiableAt_id.sub_const _)
  apply (Form1.castₗ (N := N) D.size_eq.symm).toContinuousLinearMap.differentiableAt.comp
  simpa only [Function.comp_def, Prod.fst_sub, Prod.snd_sub, add_sub_cancel,
    Submodule.subtypeL_apply, Submodule.coe_sub] using! ht.const_smul (a : ℂ)

include hradius hbound in
/-- The bound `eq:step-field-block` at the block point of a site, with the factor
`ω_M^{max(0, n - j - 1)} ≤ 1` dropped. -/
private theorem yNorm_le (hs : ‖s‖ < Real.exp κ) (hB : ‖B‖ < ε)
    (x : Site (SequenceAverages.N0 D.T)) :
    yNorm (Φ).U D.β ((D.solution D.cells s B).val - (D.solution D.cells s 0).val) (blkPt x) ≤
      CH * ‖B‖ := by
  have hy := D.yNorm_increment_le hradius hs hB (blkPt x)
  have hω : Real.exp (-(1 / 2 * (D.θ / 2) * ((D.T.R * D.T.L ^ D.T.mM : ℕ) : ℝ))) ^
      (n - D.T.toDomSeq.sc (blkPt x).1 - 1) ≤ 1 :=
    pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by
      have := D.hθ
      have : (0 : ℝ) ≤ ((D.T.R * D.T.L ^ D.T.mM : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith))
  have hη : 0 ≤ 20 * D.C₁₉ * D.T.toContSeq.c1 (1 / 2) (D.θ / 2) * Real.exp (112 * κ) *
      (Real.sqrt N * ‖B‖) := by
    have := D.hC
    have := WalkFamilies.c1_nonneg (S := D.T) (1 / 2) (D.θ / 2)
    positivity
  have hh : 1 / 5 * (20 * D.C₁₉ * D.T.toContSeq.c1 (1 / 2) (D.θ / 2) * Real.exp (112 * κ) *
      (Real.sqrt N * ‖B‖)) ≤ CH * ‖B‖ := by
    refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hbound (norm_nonneg B))
  exact hy.trans ((mul_le_of_le_one_right (by positivity) hω).trans hh)

include hradius hbound in
/-- **The field in the units of the layers** (Core `lem:step-field`(i), `eq:step-field-block`): at
a site of the layer `j`, `a_j ‖𝓗°(x)‖ ≤ C_𝐇 ‖B'‖`, with the factor `ω_M^{max(0, n - j - 1)} ≤ 1` of
`yNorm_increment_le` dropped. -/
theorem vectorBlockSpacing_mul_norm_increment_le (hs : ‖s‖ < Real.exp κ) (hB : ‖B‖ < ε)
    (x : Site (SequenceAverages.N0 D.T)) :
    vectorBlockSpacing D.T x *
      ‖fun μ ↦ ((D.solution D.cells s B).val - (D.solution D.cells s 0).val) μ x‖ ≤
        CH * ‖B‖ :=
  (site_le_yNorm _ _ _ x).1.trans (D.yNorm_le hradius hbound hs hB x)

include hradius hbound in
/-- **The covariant differences of the field in the units of the layers** (Core
`lem:step-field`(i), `eq:step-field-block`): at a site of the layer `j`,
`a_j² ‖∇_𝐔 𝓗°(x)‖ ≤ C_𝐇 ‖B'‖`, with the factor `ω_M^{max(0, n - j - 1)} ≤ 1` dropped. -/
theorem vectorBlockSpacing_sq_mul_norm_Dfw_increment_le (hs : ‖s‖ < Real.exp κ)
    (hB : ‖B‖ < ε) (x : Site (SequenceAverages.N0 D.T)) :
    vectorBlockSpacing D.T x ^ 2 * ‖fun ι : Fin 4 × Fin 4 ↦ Dfw (PairConcrete.aC D.T) (Φ).U ι.1
      (((D.solution D.cells s B).val - (D.solution D.cells s 0).val) ι.2) x‖ ≤ CH * ‖B‖ :=
  (site_le_yNorm _ _ _ x).2.trans (D.yNorm_le hradius hbound hs hB x)

include hradius hbound in
/-- **The field in the units of the step, at a site of the layer `j`** (Core `lem:step-field`(i)):
`a_j ‖𝐇(s, B')(x)‖ ≤ a_n C_𝐇 ‖B'‖`. -/
theorem vectorBlockSpacing_mul_norm_field_apply_le (hs : ‖s‖ < Real.exp κ) (hB : ‖B‖ < ε)
    (μ : Fin 4) (x : Site S.size) :
    vectorBlockSpacing D.T (x.cast D.size_eq) * ‖D.field s B μ x‖ ≤ a * (CH * ‖B‖) := by
  have hp := Lattices.sp_pos (k := D.T.k) D.T.Lpos n
  rw [field, Form1.cast_apply_eq, Pi.smul_apply, Pi.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hp, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm
    (fun ν ↦ ((D.solution D.cells s B).val - (D.solution D.cells s 0).val) ν (x.cast D.size_eq))
      μ) (vectorBlockSpacing_pos _ _).le)
    (D.vectorBlockSpacing_mul_norm_increment_le hradius hbound hs hB _)) hp.le

include hbound in
/-- A constant `C_𝐇` above `4 C₁₉ c₁(½, δ₅) e^{112κ} √N` is nonnegative. -/
theorem normConst_nonneg : 0 ≤ CH := by
  have := D.hC
  have := WalkFamilies.c1_nonneg (S := D.T) (1 / 2) (D.θ / 2)
  exact le_trans (by positivity) hbound

/-- The field has values in `𝔤^c` (Core `prop:parameter-field`(iii)). -/
theorem field_mem_lieC (s : Idx → ℂ) (B : Coarse) (μ : Fin 4) (x : Site S.size) :
    D.field s B μ x ∈ G.lieC := by
  rw [field, Form1.cast_apply_eq, Pi.smul_apply, Pi.smul_apply, Pi.sub_apply, Pi.sub_apply]
  exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem
    (retainedTripleFineSpace_mem_lie hG _ (D.solution D.cells s B) μ _)
    (retainedTripleFineSpace_mem_lie hG _ (D.solution D.cells s 0) μ _))

include hradius in
/-- Vanishing outside the selected cubes of [WL] `sec:localisation-expansion`(b), including
the empty selection at zero parameters. -/
theorem field_eq_zero (hs : ‖s‖ < Real.exp κ) (hB : ‖B‖ < ε) (hsA : ∀ i ∉ A, s i = 0)
    (μ : Fin 4) (x : Site S.size) (hx : g.cubeOf x ∉ A) :
    D.field s B μ x = 0 := by
  have h0 : ‖(0 : Coarse)‖ < ε := by rw [norm_zero]; exact (norm_nonneg _).trans_lt hB
  have hx' : g.cubeOf ((x.cast D.size_eq).cast D.size_eq.symm) ∉ A := by
    rwa [Site.cast_symm_cast]
  rw [field, Form1.cast_apply_eq, Pi.smul_apply, Pi.smul_apply, Pi.sub_apply, Pi.sub_apply,
    D.vanishes hradius hs hB hsA μ _ hx', D.vanishes hradius hs h0 hsA μ _ hx', sub_zero, smul_zero]

include hradius in
/-- The two fields agree on a wall component when the parameters and the input rows agree
there ([WL] `sec:localisation-expansion` (b), Core `prop:parameter-field`(iii), (iv)). -/
theorem field_eq_of_mem_component (hs' : ‖s‖ < Real.exp κ) (ht' : ‖t‖ < Real.exp κ)
    (hB : ‖B‖ < ε) (hB' : ‖B'‖ < ε) (hs : ∀ i ∉ A, s i = 0) (ht : ∀ i ∉ A, t i = 0)
    (hY : Y ∈ ((Γ).componentsIn A).parts) (hst : ∀ i ∈ Y, s i = t i)
    (hBB : ∀ μ y, S.pointCube n hn g y ∈ Y → B μ y = B' μ y)
    (μ : Fin 4) (x : Site S.size) (hx : g.cubeOf x ∈ Y) :
    D.field s B μ x = D.field t B' μ x := by
  have h0 : ‖(0 : Coarse)‖ < ε := by rw [norm_zero]; exact (norm_nonneg _).trans_lt hB
  have hx' : g.cubeOf ((x.cast D.size_eq).cast D.size_eq.symm) ∈ Y := by
    rwa [Site.cast_symm_cast]
  simp only [field, Form1.cast_apply_eq, Pi.smul_apply, Pi.sub_apply,
    D.agree hradius hs' ht' hB hB' hs ht hY hst hBB μ _ hx',
    D.agree hradius hs' ht' h0 h0 hs ht hY hst (fun _ _ _ ↦ rfl) μ _ hx']

/-- **The field reads the form on the selection `E` only** ([WL] `sec:localisation-expansion`). -/
theorem field_eq_of_eqOn (s : Idx → ℂ) (h : ∀ b ∈ E, B b.1 b.2 = B' b.1 b.2) :
    D.field s B = D.field s B' := by
  simp only [field, solution, localisationRows_congr h]

include hradius in
/-- **The field reads the form at the rows which begin in `Z(σ)` only**, for the parameter cubes
`σ` in the support `A` of the parameters (Core `prop:parameter-field`(iv), and the proof of
`lem:remainder-local`, "The parameters": the rows enter through `Z(σ)`).  With
`mem_ySigma_centresIn_iff`, this is the statement which the margin of `Z(σ)` in `Y(σ)` turns into
the locality of the field. -/
theorem field_eq_of_eqOn_zSigma (hs : ‖s‖ < Real.exp κ) (hB : ‖B‖ < ε) (hB' : ‖B'‖ < ε)
    (hsA : ∀ i ∉ A, s i = 0)
    (h : ∀ b : LBond D.T, b.IsLevelRow D.layer_eq E → b.val.2.1 ∈ Z (D.centresIn A) →
      B (b.levelBond D.layer_eq).1 (b.levelBond D.layer_eq).2 =
        B' (b.levelBond D.layer_eq).1 (b.levelBond D.layer_eq).2) :
    D.field s B = D.field s B' := by
  have h' : D.solution (D.centresIn A) s B = D.solution (D.centresIn A) s B' :=
    ParameterFamilies.solution_eq_of_eqOn_zSigma fun b hb ↦
      localisationRows_apply_congr fun hr ↦ h b hr hb
  simp only [field, D.restrict hradius hs hB hsA, D.restrict hradius hs hB' hsA, h']

end LocalisationChart

end CoreLean.WilsonLoop
