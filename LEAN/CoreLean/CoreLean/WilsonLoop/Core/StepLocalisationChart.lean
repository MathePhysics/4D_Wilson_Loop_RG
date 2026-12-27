module

public import CoreLean.WilsonLoop.Core.StepLocalisationRows
public import CoreLean.WilsonLoop.Core.StepLocalisationField
public import CoreLean.WilsonLoop.Core.PairSpaceUpstreamBridge
public import CoreLean.WilsonLoop.Core.ParameterFamilies
public import CoreLean.WilsonLoop.Lattice.SpacingHomogeneity
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.Separated

/-!
# The field with parameters on the full old sequence of a step

## Main definitions

* `StepLocalisationGrid` compares the cells, sites and walls of the two grids.
* `ParameterFieldData` supplies the families with the conclusions of Core `prop:parameter-field`
  (`ParameterFamilies`) and an admissible quadruple on a sequence.
* `StepLocalisationChart` relates the parameter cubes, background and numbers of Core
  `prop:parameter-field` to the grid and the bonds of the step.
* `StepLocalisationChart.field` is the difference of the two solutions in step units.

## Main statements

* `StepLocalisationChart.exists_isLocalisationField` derives [WL] (b), (c) from the chart.
  Only the identification of the real move at one, (a′), is needed separately.

## Implementation notes

Use `PFMono` before splitting a region. The component is its own reachable set, so
`splitBy_reach` supplies the separation hypothesis of `PFConclusions`(iv). For the two
suprema use `step_field_ii` directly: `fieldBounds_uniform` rounds both up to the larger
Hölder constant. Changing units multiplies the field by `a_n` and its differences by `a_n²`.

## References

* Core `prop:parameter-field`(iii)–(v), `lem:step-field`(i), (ii), `eq:parameter-step-field`.
* [WL] `sec:localisation-expansion`, `eq:localised-h-bound`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies
  PartitionUnity MultiscaleAverages Cubes CubeGrid

variable {N : ℕ} [NeZero N] {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]
  {H : HistoryTests C G} {e R n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Idx" => CubeGrid.Idx (C.pi n hk.le)
local notation "Coarse" => Form1 N (C.cellNum n)
local notation "Fine" T:max => Form1 N (SequenceAverages.N0 T)
local notation "TorOf" T:max => Tor (ellT (SeqDom.L T) (SeqDom.mT T))

/-- The comparison of the localisation grid `π_n` with the grid of the full old sequence
(Core `def:grids`, `def:parameter-operators`, [WL] `sec:localisation-expansion`).
This comparison uses only the geometry of the step. -/
structure StepLocalisationGrid (C : CubeSystem) {n : ℕ} (hn : n ≤ C.k) where
  /-- The old sequence on the torus with the block size of the walks, `M_w`. -/
  T : SeqDom
  /-- The sole layer is `Γ_n = T⁽ⁿ⁾` (Core `eq:layers`). -/
  full : T.IsFull n
  /-- The common scale factor `L`. -/
  L_eq : T.L = C.L
  /-- The fine lattice of the step has side `N₀`. -/
  size_eq : C.size = SequenceAverages.N0 T
  /-- The side of `T⁽ⁿ⁾` is the number of cells of order `n` per direction. -/
  layer_eq : nn (hS T) T.mT T.k n = C.cellNum n
  /-- The grid `π_n` of side `M a_n` fits in the torus. -/
  hmn : C.eM + n ≤ T.mT + T.k
  /-- The finite set of centres of `π_n`. -/
  cells : Finset (TorOf T)
  /-- With `Y_c = ∅`, every cube of `π_n` carries a parameter. -/
  centres : (cells : Set _) = paramCubes (S := T) C.eM n ∅
  /-- Read a torus centre as a step cube index. Values away from centres are unused. -/
  index : TorOf T → (C.pi n hn).Idx
  /-- A fine site lies in the same cube in both grids. -/
  fine : ∀ c ∈ cells, ∀ x, T.ef x ∈ cell (piSide (S := T) C.eM n) c →
    index c = (C.pi n hn).cubeOf (x.cast size_eq.symm)
  /-- The first end of a layer bond lies in the cube of the coarse site. -/
  coarse : ∀ c ∈ cells, ∀ b : LBond T, b.val.2.1 ∈ cell (piSide (S := T) C.eM n) c →
    index c = C.cellCube n hn ((full.lbondEquiv b).2.cast layer_eq)
  /-- A wall step projects to equality or wall adjacency in the step grid. -/
  wall : ∀ c d, StepIn (ellT T.L T.mT) (piSide (S := T) C.eM n) cells c d →
    index c = index d ∨ (wallGraph (ZMod (CubeGrid.num (C.pi n hn)))).Adj (index c) (index d)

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

/-- A comparison of the step grid with the sequence carrying the parameter field.
The assumptions include `PFConclusions` and `PFMono` for the supplied families. Only the
configuration of the admissible quadruple is identified with the step background here.
The choice of the families of Core `lem:second-operator-walks` and of the remaining entries
`v.2 = (0, 0, J(U_{n+1}))` belongs to the construction of [WL]'s `𝐇`. Its identification
at one with the block background up to gauge is a separate requirement (a′),
`StepLocalisationChart.RealisesBlockField`. -/
structure StepLocalisationChart (S : H.BoundaryChangeStep e R σ) (hG : G.LieInput)
    (κ : ℝ) extends StepLocalisationGrid C hk.le, ParameterFieldData T hG C.eM n κ where
  /-- The moved configuration on the fine lattice is the step background `U_{n+1}`. -/
  config : (Quad.move (S := T) U v).U = S.background.toConfig.cast size_eq

namespace StepLocalisationChart

variable {S : H.BoundaryChangeStep e R σ} {hG : G.LieInput} {κ ε CH : ℝ}
  (D : StepLocalisationChart S hG κ)
  (hradius : Real.exp (112 * κ) * (Real.sqrt N * ε) ≤ D.c₁₂)
  (hbound : 4 * D.C₁₉ * D.T.toContSeq.c1 (1 / 2) (D.θ / 2) *
    Real.exp (112 * κ) * Real.sqrt N ≤ CH)

local notation "Z" A:max => ZSigma D.hD C.eM n ∅ A
local notation "rows" => D.full.localisationRows hG D.layer_eq (C.stepBonds hk σ.region)
local notation "Φ" => Quad.move (S := D.T) D.U D.v

/-- The field of Core `prop:parameter-field` on a set of centres, with the parameters and
rows read on the step grid. -/
def solution (A : Finset (TorOf D.T)) (s : Idx → ℂ) (B : Coarse) :=
  paramField hG C.eM n ∅ A D.ωH D.KH D.ω₀ D.K₀ D.ωT D.KT D.a₃ D.a₅
    (extendParam A (fun c ↦ s (D.index c))) Φ (rowsOf (Z A) (rows B))

/-- The difference of the two solutions for the supplied families and quadruple, in step
units. For the families of Core `lem:second-operator-walks` and the quadruple
`(U_{n+1}, 0, 0, J(U_{n+1}))` this is [WL]'s `𝐇` of `sec:localisation-expansion`
(Core `eq:parameter-step-field`). -/
def field (s : Idx → ℂ) (B : Coarse) : Form1 N C.size :=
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
    D.full.ac_mul_norm_localisationRows_le hG D.layer_eq (C.stepBonds hk σ.region) B c.val

local notation "Γ" => wallGraph (ZMod (CubeGrid.num (C.pi n hk.le)))
local notation "box" => cell (piSide (S := D.T) C.eM n)

private def selected (A : Finset Idx) : Finset D.cells :=
  Finset.univ.filter fun c ↦ D.index c ∈ A

private theorem mem_selected (A : Finset Idx) (c : TorOf D.T) :
    c ∈ finT (D.selected A) ↔ c ∈ D.cells ∧ D.index c ∈ A := by
  by_cases hc : c ∈ D.cells
  · rw [mem_finT (D.selected A) (⟨c, hc⟩ : D.cells)]
    simp [selected, hc]
  · exact iff_of_false (fun h ↦ hc (finT_sub _ h)) (fun h ↦ hc h.1)

private def region (A : Finset Idx) : Set (TorOf D.T) :=
  ⋃ c ∈ finT (D.selected A), box c

private theorem mem_region (A : Finset Idx) (x : Site (SequenceAverages.N0 D.T)) :
    D.T.ef x ∈ D.region A ↔ (C.pi n hk.le).cubeOf (x.cast D.size_eq.symm) ∈ A := by
  simp only [region, Set.mem_iUnion, D.mem_selected]
  constructor
  · rintro ⟨c, ⟨hc, hi⟩, hx⟩
    rwa [← D.fine c hc x hx]
  · intro hi
    obtain ⟨c, hc, hx⟩ := cells_cover (RetainedSmallField.gridSide_pos D.T C.eM n) (D.T.ef x)
    have hc' : c ∈ D.cells := D.centres.superset ⟨hc, fun h ↦ h hx⟩
    exact ⟨c, ⟨hc', (D.fine c hc' x hx).symm ▸ hi⟩, hx⟩

/-- A wall component is exactly the region reached from its cells (Core
`prop:parameter-field`(iv)). Use these cells as the centre in `splitBy_reach`. -/
private theorem split {A Y : Finset Idx} (hY : Y ∈ ((Γ).componentsIn A).parts) :
    SplitBy (hD := D.hD) (RW := D.RW) (YSigma (S := D.T) C.eM n ∅ (finT (D.selected A)))
      (D.T.ef ⁻¹' D.region Y) := by
  let cs := fun W ↦ (finT (D.selected W) : Set (TorOf D.T))
  have sub (W) : cs W ⊆ D.cells := fun _ hc ↦ finT_sub _ hc
  have lat (W) : cs W ⊆ Lat (ellT D.T.L D.T.mT) (piSide (S := D.T) C.eM n) :=
    fun c hc ↦ (show c ∈ paramCubes (S := D.T) C.eM n ∅ by
      rw [← D.centres]; exact sub W hc).1
  have hsub : cs Y ⊆ cs A := fun c hc ↦ (D.mem_selected A c).2
    ⟨sub Y hc, ((Γ).componentsIn A).le hY ((D.mem_selected Y c).1 hc).2⟩
  have hr : reachCells (S := D.T) C.eM n (cs Y) (cs A) = cs Y := by
    unfold reachCells
    rw [Set.union_eq_self_of_subset_left hsub]
    ext c
    refine ⟨?_, fun hc ↦ ⟨c, hc, .refl⟩⟩
    rintro ⟨d, hd, hp⟩
    induction hp with
    | refl => exact hd
    | @tail u v _ huv ih =>
      have hu := ((D.mem_selected Y u).1 ih).2
      have hv := ((D.mem_selected A v).1 huv.2.1).2
      refine (D.mem_selected Y v).2 ⟨sub A huv.2.1, ?_⟩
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

variable {s t : (C.pi n hk.le).Idx → ℂ} {B B' : Form1 N (C.cellNum n)}
  {A Y : Finset (C.pi n hk.le).Idx}

include hradius in
private theorem restrict (hs : ‖s‖ < Real.exp κ) (hB : ‖B‖ < ε)
    (hsA : ∀ i ∉ A, s i = 0) :
    (D.solution D.cells s B).val = (D.solution (finT (D.selected A)) s B).val :=
  D.mono ∅ D.cells D.centres.subset D.U D.v D.lie D.skew (D.adm.mono (Set.subset_univ _))
    (rows B) (D.full.localisationRows_mem _ _ _ _) (fun a _ ↦ D.small hradius hB a)
    (D.selected A) (fun c ↦ s (D.index c)) (fun _ ↦ (norm_le_pi_norm _ _).trans_lt hs)
    (fun _ hc ↦ hsA _ fun h ↦ hc (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))

include hradius in
private theorem vanishes (hs : ‖s‖ < Real.exp κ) (hB : ‖B‖ < ε)
    (hsA : ∀ i ∉ A, s i = 0) (μ : Fin 4) (x : Site (SequenceAverages.N0 D.T))
    (hx : (C.pi n hk.le).cubeOf (x.cast D.size_eq.symm) ∉ A) :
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
    (hBB : ∀ μ y, C.cellCube n hk.le y ∈ Y → B μ y = B' μ y)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 D.T))
    (hx : (C.pi n hk.le).cubeOf (x.cast D.size_eq.symm) ∈ Y) :
    (D.solution D.cells s B).val μ x = (D.solution D.cells t B').val μ x := by
  rw [D.restrict hradius hs hB hsA, D.restrict hradius ht hB' htA]
  let a := finT (D.selected A)
  have ha : (a : Set _) ⊆ paramCubes (S := D.T) C.eM n ∅ :=
    (Finset.coe_subset.mpr (finT_sub _)).trans D.centres.subset
  have hadm := D.adm.mono (Set.subset_univ (YSigma (S := D.T) C.eM n ∅ a))
  have hloc := (D.pf ∅ a ha D.U (fun c ↦ s (D.index c)) D.v D.lie D.skew hadm
    (fun _ ↦ (norm_le_pi_norm _ _).trans_lt hs)).2.2.2.1
  have he : formP (S := D.T) (D.region Y) (D.solution a t B').val =
      formP (D.region Y) (D.solution a s B).val := by
    refine hloc (D.region Y) D.U (fun c ↦ t (D.index c)) D.v D.lie D.skew hadm
      (fun _ ↦ (norm_le_pi_norm _ _).trans_lt ht) (D.split hY)
      ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩ ?_
      _ _ (fun c ↦ D.full.localisationRows_mem _ _ _ B c.val)
      (fun c ↦ D.full.localisationRows_mem _ _ _ B' c.val)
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
        obtain ⟨hcell, hi⟩ := (D.mem_selected Y c).mp hc
        rw [D.full.localisationRows_eq, D.full.localisationRows_eq,
          hBB _ _ (D.coarse c hcell b.val hbc ▸ hi)]
      · rfl
  simpa only [formP, ite_eq_left ((D.mem_region Y x).2 hx)] using
    congrFun (congrFun he.symm μ) x

local notation "W" => (Idx → ℂ) × Coarse
local notation "a" => sp D.T.L D.T.k n

private theorem norm_Dfw (A : Fine D.T) (μ ν : Fin 4) (x : Site C.size) :
    ‖Dfw ((C.L : ℂ) ^ n)⁻¹ S.background.toConfig ν
      (Form1.cast D.size_eq.symm ((a : ℂ) • A) μ) x‖ =
    a ^ 2 * ‖Dfw (PairConcrete.aC D.T) (Φ).U ν (A μ) (x.cast D.size_eq)‖ := by
  have hη : ((C.L : ℂ) ^ n)⁻¹ = (a : ℂ)⁻¹ * PairConcrete.aC D.T := by
    have hp := (a0_pos D.T).ne'
    rw [← D.L_eq, sp, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, mul_inv]
    rw [mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp), mul_one]
  rw [← Dfw_cast D.size_eq, Form1.cast_cast, D.config, hη, Dfw_mul_spacing, inv_inv,
    Pi.smul_apply, Form1.cast_rfl, Dfw_smul_form, norm_smul, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Lattices.sp_pos (k := D.T.k) D.T.Lpos n), ← mul_assoc, sq]

include hradius hbound in
/-- Joint holomorphy and the two pointwise estimates in the units of the step
(Core `lem:step-field`(i), (ii), [WL] `eq:localised-h-bound`). -/
theorem differentiableAt_and_norm_le (hn : 1 ≤ n) (hs : ‖s‖ < Real.exp κ)
    (hB : ‖B‖ < ε) :
    DifferentiableAt ℂ (fun p : W ↦ D.field p.1 p.2) (s, B) ∧
    (∀ μ x, ‖D.field s B μ x‖ ≤ CH * ‖B‖) ∧
    ∀ μ ν x, ‖Dfw ((C.L : ℂ) ^ n)⁻¹ S.background.toConfig ν (D.field s B μ) x‖ ≤ CH * ‖B‖ := by
  have hL := D.hL
  have hR := D.hR
  have h := step_field_i hG (D.pf ∅) D.hC (by omega) (by omega) D.hθ D.hr
    D.cells D.centres.subset D.U (fun c ↦ s (D.index c)) D.v D.lie D.skew
    (D.adm.mono (Set.subset_univ _)) (fun _ ↦ (norm_le_pi_norm _ _).trans_lt hs)
    _ (fun c ↦ D.full.localisationRows_mem _ _ _ B c.val) (D.small hradius hB D.cells)
    (fun c _ ↦ ⟨D.full.scale_eq c.val, D.full.sc_eq _⟩)
    (Bb := Real.sqrt N * ‖B‖) (by positivity)
    (fun c ↦ D.full.ac_mul_norm_localisationRows_le _ _ _ B c.val)
  constructor
  · let τ : W →L[ℂ] (D.cells → ℂ) := ContinuousLinearMap.pi fun c ↦
      (ContinuousLinearMap.proj (D.index c)).comp (ContinuousLinearMap.fst ℂ _ _)
    let χ : W →L[ℂ] (retainedTripleSetRows (S := D.T) (Z D.cells) → Mat) :=
      ContinuousLinearMap.pi fun c ↦ (ContinuousLinearMap.proj c.val).comp
        ((rows).comp (ContinuousLinearMap.snd ℂ _ _))
    have hd := h.2.1 W τ 0 χ (by simpa using fun _ : W ↦ D.lie)
      (by simpa using fun _ : W ↦ D.skew)
    have hf : AnalyticAt ℂ (fun w : W ↦ D.solution D.cells (s + w.1) (B + w.2) -
        D.solution D.cells (s + w.1) 0) 0 := by
      simpa only [solution, map_add, map_zero, zero_apply, add_zero] using! hd
    have hg := (retainedTripleFineSpace hG (Z D.cells)).subtypeL.differentiableAt.comp
      (0 : W) hf.differentiableAt
    rw [← sub_self (s, B)] at hg
    have ht := hg.comp (f := fun p : W ↦ p - (s, B)) (s, B)
      (differentiableAt_id.sub_const _)
    apply (Form1.castₗ (N := N) D.size_eq.symm).toContinuousLinearMap.differentiableAt.comp
    simpa only [Function.comp_def, Prod.fst_sub, Prod.snd_sub, add_sub_cancel,
      Submodule.subtypeL_apply, Submodule.coe_sub] using! ht.const_smul (a : ℂ)
  · let A := (D.solution D.cells s B).val - (D.solution D.cells s 0).val
    let η := 20 * D.C₁₉ * D.T.toContSeq.c1 (1 / 2) (D.θ / 2) * Real.exp (112 * κ) *
      (Real.sqrt N * ‖B‖)
    have hK (x : Site (SequenceAverages.N0 D.T)) :
        a / vectorBlockSpacing D.T x * yNorm (Φ).U D.β A (blkPt x) ≤ η / 5 := by
      rw [vectorBlockSpacing_eq_sp, D.full.sc_eq,
        div_self (Lattices.sp_pos (k := D.T.k) D.T.Lpos n).ne', one_mul]
      have hy := h.2.2.2 (blkPt x)
      rw [sc_bcB, D.full.sc_eq, Nat.sub_self, Nat.zero_sub, pow_zero, mul_one] at hy
      unfold A solution
      rw [map_zero, div_eq_inv_mul]
      simpa only [one_div, η] using! hy
    have hAd (p : List (Bond (SequenceAverages.N0 D.T))) (X : Mat) :
        ‖Ad ((Φ).U.hol p) X‖ ≤ 2 * ‖X‖ := by
      rw [D.config, ← GField.toConfig_cast]
      rw [SmallPlaquettes.norm_Ad_unitary G ((S.background.cast D.size_eq).hol_mem p)]
      linarith [norm_nonneg X]
    have hpt := (step_field_ii D.hL (Φ).U D.hβ A n Set.univ
      (fun x _ ↦ by rw [D.full.sc_eq]; exact ⟨le_rfl, hn⟩)
      (fun x _ ↦ hK x) (fun p _ _ ↦ hAd p)).1
    have hh : η / 5 ≤ CH * ‖B‖ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))
      unfold η
      exact le_of_eq (by ring)
    constructor
    · intro μ x
      rw [field, Form1.cast_apply_eq, Pi.smul_apply, Pi.smul_apply, norm_smul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Lattices.sp_pos (k := D.T.k) D.T.Lpos n)]
      exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i ↦ A i (x.cast D.size_eq)) μ)
        (Lattices.sp_pos (k := D.T.k) D.T.Lpos n).le).trans ((hpt _ (Set.mem_univ _)).1.trans hh)
    · intro μ ν x
      rw [field, D.norm_Dfw]
      exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (ν, μ))
        (sq_nonneg _)).trans ((hpt _ (Set.mem_univ _)).2.trans hh)

include hradius in
/-- Joint holomorphy in the parameters and block field (Core `lem:step-field`(i)). -/
theorem differentiableAt_field (hn : 1 ≤ n) (hs : ‖s‖ < Real.exp κ) (hB : ‖B‖ < ε) :
    DifferentiableAt ℂ (fun p : W ↦ D.field p.1 p.2) (s, B) :=
  (D.differentiableAt_and_norm_le hradius le_rfl hn hs hB).1

include hbound in
private theorem normConst_nonneg : 0 ≤ CH := by
  have := D.hC
  have := WalkFamilies.c1_nonneg (S := D.T) (1 / 2) (D.θ / 2)
  exact le_trans (by positivity) hbound

include hradius hbound in
/-- The supremum bound on the full lattice ([WL] `eq:localised-h-bound`). -/
theorem norm_field_le (hn : 1 ≤ n) (hs : ‖s‖ < Real.exp κ) (hB : ‖B‖ < ε) :
    ‖D.field s B‖ ≤ CH * ‖B‖ := by
  have h := mul_nonneg (D.normConst_nonneg hbound) (norm_nonneg B)
  exact (pi_norm_le_iff_of_nonneg h).2 fun μ ↦ (pi_norm_le_iff_of_nonneg h).2
    ((D.differentiableAt_and_norm_le hradius hbound hn hs hB).2.1 μ)

include hradius hbound in
/-- The bound on the covariant differences ([WL] `eq:localised-h-bound`). -/
theorem norm_Dfw_field_le (hn : 1 ≤ n) (hs : ‖s‖ < Real.exp κ) (hB : ‖B‖ < ε) :
    ∀ μ ν x, ‖Dfw ((C.L : ℂ) ^ n)⁻¹ S.background.toConfig ν (D.field s B μ) x‖ ≤ CH * ‖B‖ :=
  (D.differentiableAt_and_norm_le hradius hbound hn hs hB).2.2

include hradius in
/-- Vanishing outside the selected cubes of [WL] `sec:localisation-expansion`(b), including
the empty selection at zero parameters. -/
theorem field_eq_zero (hs : ‖s‖ < Real.exp κ) (hB : ‖B‖ < ε) (hsA : ∀ i ∉ A, s i = 0)
    (μ : Fin 4) (x : Site C.size) (hx : (C.pi n hk.le).cubeOf x ∉ A) :
    D.field s B μ x = 0 := by
  have h0 : ‖(0 : Coarse)‖ < ε := by rw [norm_zero]; exact (norm_nonneg _).trans_lt hB
  have hx' : (C.pi n hk.le).cubeOf ((x.cast D.size_eq).cast D.size_eq.symm) ∉ A := by
    rwa [Site.cast_symm_cast]
  rw [field, Form1.cast_apply_eq, Pi.smul_apply, Pi.smul_apply, Pi.sub_apply, Pi.sub_apply,
    D.vanishes hradius hs hB hsA μ _ hx', D.vanishes hradius hs h0 hsA μ _ hx', sub_zero, smul_zero]

include hradius in
/-- The two fields agree on a wall component when the parameters and the input rows agree
there ([WL] `sec:localisation-expansion` (b), Core `prop:parameter-field`(iii), (iv)). -/
theorem field_eq_of_mem_component (hs' : ‖s‖ < Real.exp κ) (ht' : ‖t‖ < Real.exp κ)
    (hB : ‖B‖ < ε) (hB' : ‖B'‖ < ε) (hs : ∀ i ∉ A, s i = 0) (ht : ∀ i ∉ A, t i = 0)
    (hY : Y ∈ ((Γ).componentsIn A).parts) (hst : ∀ i ∈ Y, s i = t i)
    (hBB : ∀ μ y, C.cellCube n hk.le y ∈ Y → B μ y = B' μ y)
    (μ : Fin 4) (x : Site C.size) (hx : (C.pi n hk.le).cubeOf x ∈ Y) :
    D.field s B μ x = D.field t B' μ x := by
  have h0 : ‖(0 : Coarse)‖ < ε := by rw [norm_zero]; exact (norm_nonneg _).trans_lt hB
  have hx' : (C.pi n hk.le).cubeOf ((x.cast D.size_eq).cast D.size_eq.symm) ∈ Y := by
    rwa [Site.cast_symm_cast]
  simp only [field, Form1.cast_apply_eq, Pi.smul_apply, Pi.sub_apply,
    D.agree hradius hs' ht' hB hB' hs ht hY hst hBB μ _ hx',
    D.agree hradius hs' ht' h0 h0 hs ht hY hst (fun _ _ _ ↦ rfl) μ _ hx']

/-- In [WL] `sec:localisation-expansion` the input enters only through the step bonds. -/
theorem field_eq_of_eqOn_stepBonds (s : Idx → ℂ)
    (h : ∀ μ x, (μ, x) ∈ C.stepBonds hk σ.region → B μ x = B' μ x) :
    D.field s B = D.field s B' := by
  have he : rows B = rows B' := by
    funext b
    rw [D.full.localisationRows_eq, D.full.localisationRows_eq]
    split
    · next hb => rw [h _ _ hb]
    · rfl
  simp only [field, solution, he]

/-- The real identification (a′) of [WL] `sec:localisation-expansion`, Core
`prop:action-fluctuation` and `thm:background-field`(iii), at the field of this chart. -/
abbrev RealisesBlockField (ε : ℝ) : Prop := S.MovesToBlockBackground ε D.field

include hradius hbound in
/-- The field on the grid of [WL] satisfies (b), (c) and reads only the step bonds.
The separate real ball `εᵣ` is used only for (a′) (Core `prop:action-fluctuation`). -/
theorem exists_isLocalisationField (hn : 1 ≤ n) (hκ : 0 < κ) (hε : 0 < ε)
    {εᵣ : ℝ} (hmove : D.RealisesBlockField εᵣ) :
    ∃ F, S.IsLocalisationField (Real.exp κ) ε εᵣ CH F := by
  let F : LocalisationField G C.size (C.cellNum n) Idx :=
    { toFun := D.field
      paramRadius := Real.exp κ
      fieldRadius := ε
      normConst := CH
      one_lt_paramRadius := Real.one_lt_exp_iff.mpr hκ
      fieldRadius_pos := hε
      normConst_nonneg := D.normConst_nonneg hbound
      differentiableOn := by
        rintro ⟨t, B⟩ ⟨ht, hB⟩
        exact (D.differentiableAt_field hradius hn (mem_ball_zero_iff.mp ht)
          (mem_ball_zero_iff.mp hB)).differentiableWithinAt
      mem_lieC := by
        intro t B _ _ _ μ x
        rw [field, Form1.cast_apply_eq, Pi.smul_apply, Pi.smul_apply, Pi.sub_apply, Pi.sub_apply]
        exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem
          (retainedTripleFineSpace_mem_lie hG _ (D.solution D.cells t B) μ _)
          (retainedTripleFineSpace_mem_lie hG _ (D.solution D.cells t 0) μ _))
      norm_le := fun _ _ ht hB ↦ D.norm_field_le hradius hbound hn ht hB
      toFun_zero_left := fun B hB ↦ funext fun μ ↦ funext fun x ↦ D.field_eq_zero hradius
        (s := 0) (A := ∅) (by rw [norm_zero]; exact Real.exp_pos _) hB (fun _ _ ↦ rfl) μ x
        (Finset.notMem_empty _) }
  refine ⟨F, rfl, rfl, rfl, ⟨?_, ?_⟩, ?_, ?_, hmove⟩
  · intro A s B hp hs
    exact D.field_eq_zero hradius (F.mem_domain.mp hp).1 (F.mem_domain.mp hp).2 hs
  · intro A Y s t B B' hp hp' hs ht hY hst hBB μ x hx
    obtain ⟨hs', hB⟩ := F.mem_domain.mp hp
    obtain ⟨ht', hB'⟩ := F.mem_domain.mp hp'
    exact D.field_eq_of_mem_component hradius hs' ht' hB hB' hs ht hY hst hBB μ x hx
  · intro s B B' _ _ h
    exact D.field_eq_of_eqOn_stepBonds s h
  · intro s B hp
    exact D.norm_Dfw_field_le hradius hbound hn (F.mem_domain.mp hp).1 (F.mem_domain.mp hp).2

end StepLocalisationChart

end CoreLean.WilsonLoop
