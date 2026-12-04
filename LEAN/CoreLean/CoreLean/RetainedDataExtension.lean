import CoreLean.RetainedDataExtensionStatement
import CoreLean.RetainedAdmissiblePairChartBounds

/-! The layer geometry and extension of data across adjacent truncations. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths RetainedGauge
  RelativeAverage BlockPaths BlockHolonomies BlockFormDirichlet LayerBump SFBounds
  RetainedInteriorParentChain
open scoped Matrix.Norms.L2Operator

noncomputable section

local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))
local notation "Level[" S ", " j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Mat[" N "]" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN[" N "]" => Mat[N]ˣ

/-- Truncation preserves every layer bond below its last active layer. -/
theorem dataExtension_bond_below_truncation (S : SeqDom) (m : ℕ)
    (q : ℕ × Torus[S] × Fin 4) (hq : q.1 < m) :
    SequenceIndex.IsLayerBond (S.truncate m) q ↔ SequenceIndex.IsLayerBond S q := by
  unfold SequenceIndex.IsLayerBond
  rw [S.truncate_Ω_of_le hq.le, S.truncate_Ω_of_le (Nat.succ_le_of_lt hq)]
  rfl

/-- The last layer of a truncation consists of the bonds with an endpoint in its last domain. -/
theorem dataExtension_bond_at_truncation (S : SeqDom) (m : ℕ) (hm : m ≤ S.k)
    (y : Torus[S]) (i : Fin 4) :
    SequenceIndex.IsLayerBond (S.truncate m) (m, y, i) ↔
      y ∈ S.TL m ∧ (y ∈ S.Ω m ∨ y + step S m i ∈ S.Ω m) := by
  unfold SequenceIndex.IsLayerBond
  change m ≤ S.k ∧ y ∈ S.TL m ∧
    (y ∈ (S.truncate m).Ω m ∨ y + step S m i ∈ (S.truncate m).Ω m) ∧
    y ∉ (S.truncate m).Ω (m + 1) ∧ y + step S m i ∉ (S.truncate m).Ω (m + 1) ↔ _
  rw [S.truncate_Ω_of_le (le_refl m), S.truncate_Ω_of_lt (Nat.lt_succ_self m)]
  exact ⟨fun h => ⟨h.2.1, h.2.2.1⟩,
    fun h => ⟨hm, h.1, h.2, Set.notMem_empty _, Set.notMem_empty _⟩⟩

/-- A retained bond up to the lower truncation's last layer survives there. -/
def dataExtensionLowerBond (S : SeqDom) (j : ℕ) (c : LBond (S.truncate (j + 1)))
    (hc : c.scale ≤ j) : LBond (S.truncate j) :=
  ⟨c.val, by
    have hUpper := (dataExtension_bond_below_truncation S (j + 1) c.val
      (Nat.lt_succ_of_le hc)).mp c.property
    by_cases hScale : c.scale < j
    · exact (dataExtension_bond_below_truncation S j c.val hScale).mpr hUpper
    have hEq : c.val.1 = j := by
      change c.scale = j
      omega
    rcases c with ⟨⟨l, y, i⟩, _⟩
    change l = j at hEq
    subst l
    exact (dataExtension_bond_at_truncation S j hUpper.1 y i).mpr
      ⟨hUpper.2.1, hUpper.2.2.1⟩⟩

@[simp]
theorem dataExtensionLowerBond_val (S : SeqDom) (j : ℕ) (c : LBond (S.truncate (j + 1)))
    (hc : c.scale ≤ j) : (dataExtensionLowerBond S j c hc).val = c.val := rfl

/-- The layers at and above the last active scale are read in the same torus coordinates
in both truncations. -/
theorem dataExtension_lower_bond_iff (S : SeqDom) (j : ℕ)
    (q : ℕ × Torus[S] × Fin 4) :
    SequenceIndex.IsLayerBond (S.truncate j) q ↔
      SequenceIndex.IsLayerBond (S.truncate (j + 1)) q ∧
        (q.1 ≤ j) ∨
      q.1 = j ∧ q.1 ≤ S.k ∧ q.2.1 ∈ S.TL j ∧
        (q.2.1 ∈ S.Ω j ∨ q.2.1 + step S j q.2.2 ∈ S.Ω j) ∧
        (q.2.1 ∈ S.Ω (j + 1) ∨ q.2.1 + step S j q.2.2 ∈ S.Ω (j + 1)) := by
  rcases q with ⟨l, y, i⟩
  by_cases hlt : l < j
  · rw [dataExtension_bond_below_truncation S j _ hlt,
      dataExtension_bond_below_truncation S (j + 1) _ (hlt.trans (Nat.lt_succ_self j))]
    simp only [hlt.le, and_true, Nat.ne_of_lt hlt, false_and, or_false]
  by_cases hgt : j < l
  · constructor
    · intro h
      have hEnds := h.2.2.1
      change y ∈ (S.truncate j).Ω l ∨ y + step S l i ∈ (S.truncate j).Ω l at hEnds
      rw [S.truncate_Ω_of_lt hgt] at hEnds
      exact hEnds.elim (fun hy => (Set.notMem_empty _ hy).elim)
        (fun hy => (Set.notMem_empty _ hy).elim)
    · rintro (⟨_, hj⟩ | ⟨he, _⟩)
      · exact (not_le_of_gt hgt hj).elim
      · exact (Nat.ne_of_gt hgt he).elim
  have he : l = j := by omega
  subst l
  by_cases hj : j ≤ S.k
  · refine (dataExtension_bond_at_truncation S j hj y i).trans ?_
    have hUpper := dataExtension_bond_below_truncation S (j + 1) (j, y, i) (Nat.lt_succ_self j)
    constructor
    · intro h
      by_cases hb : y ∈ S.Ω (j + 1) ∨ y + step S j i ∈ S.Ω (j + 1)
      · exact Or.inr ⟨rfl, hj, h.1, h.2, hb⟩
      · exact Or.inl ⟨hUpper.mpr ⟨hj, h.1, h.2, fun hy => hb (Or.inl hy),
          fun hy => hb (Or.inr hy)⟩, le_rfl⟩
    · rintro (⟨h, _⟩ | ⟨_, _, hy, hEnds, _⟩)
      · have hOld := hUpper.mp h
        exact ⟨hOld.2.1, hOld.2.2.1⟩
      · exact ⟨hy, hEnds⟩
  · exact ⟨fun h => (hj h.1).elim, fun h => by
      rcases h with ⟨h, _⟩ | ⟨_, h, _⟩
      · exact (hj h.1).elim
      · exact (hj h).elim⟩

/-- A selected outer block lies in the preceding domain and in the neighbourhood
where the stronger plaquette bound is available. -/
theorem dataExtension_outerBlock (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) {y z : Torus[S]}
    (hy : y ∈ S.TL (j + 1)) (hyOut : y ∉ S.Ω (j + 1))
    (hyNear : y ∈ dataExtensionNear S (S.Ω (j + 1)) (3 * sp S.L S.k (j + 1)))
    (hz : z ∈ S.Δy (j + 1, y)) :
    z ∈ S.Ω j ∧ z ∉ S.Ω (j + 1) ∧ z ∈ dataExtensionBoundary S (j + 1) := by
  obtain ⟨hzCell, hzFine⟩ := S.mem_Δy.mp hz
  obtain ⟨w, hw, hNear⟩ := hyNear
  have hRadius : 0 < sp S.L S.k (j + 1) := Lattices.sp_pos S.Lpos _
  have hzy : dist z y ≤ sp S.L S.k (j + 1) / 2 := Metric.mem_closedBall.mp hzCell
  have hzw : dist z w ≤ 7 / 2 * sp S.L S.k (j + 1) := by
    exact (dist_triangle z y w).trans (by linarith only [hzy, hNear])
  have hzPrev : z ∈ S.Ω j := by
    have hdist : dist z w < 4 * sp S.L S.k (j + 1) :=
      lt_of_le_of_lt hzw (by linarith only [hRadius])
    have hz' := S.layer_bonds_i (c := 4) (by exact_mod_cast hRM) (Nat.succ_le_of_lt hj) hw hdist
    simpa only [Nat.succ_sub_one] using hz'
  have hzOut : z ∉ S.Ω (j + 1) := by
    intro hzΩ
    rw [S.Ω_eq_cells (Nat.succ_le_of_lt hj)] at hzΩ
    obtain ⟨v, ⟨hv, hvΩ⟩, hzv⟩ := Set.mem_iUnion₂.mp hzΩ
    obtain ⟨_, _, hUnique⟩ := S.unique_cell (Nat.succ_le_of_lt hj) hzFine
    have hyv : y = v := (hUnique y ⟨hy, hzCell⟩).trans (hUnique v ⟨hv, hzv⟩).symm
    exact hyOut (hyv.symm ▸ hvΩ)
  exact ⟨hzPrev, hzOut, ⟨w, hw, hzw.trans (by linarith only [hRadius])⟩,
    ⟨z, hzOut, by rw [dist_self]; positivity⟩⟩

/-- The level coordinates of a selected outer block lie in the lower layer
and the small-plaquette region. -/
theorem dataExtension_outerLevelBlock (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) (y : Level[S, j + 1])
    (hyOut : levelPoint S (j + 1) y ∉ S.Ω (j + 1))
    (hyNear : levelPoint S (j + 1) y ∈
      dataExtensionNear S (S.Ω (j + 1)) (3 * sp S.L S.k (j + 1)))
    {z : Level[S, j]}
    (hz : z ∈ RetainedCloseTransports.block (up (hS S) S.mT S.k j y) (hS S)) :
    levelPoint S j z ∈ S.Ω j ∧ levelPoint S j z ∉ S.Ω (j + 1) ∧
      levelPoint S j z ∈ dataExtensionBoundary S (j + 1) := by
  obtain ⟨p, rfl⟩ := (RetainedInteriorStraddling.block_coordinates _ _ _).mp hz
  have hCell := child_mem_parent_cell S hj y (offP (hS S) p) (offP_inM _ p)
  have hFine := T_zero_of_mem S (levelPoint_mem_lattice S hj.le
    (ofs (up (hS S) S.mT S.k j y) (offP (hS S) p)))
  exact dataExtension_outerBlock S hj hRM (levelPoint_mem_lattice S hj.succ_le y) hyOut hyNear
    (S.mem_Δy.mpr ⟨hCell, hFine⟩)

private theorem dataExtension_layerConfig_mem {N : ℕ} (G : GaugeGroup N) (S : SeqDom)
    (V : LBond S → GLN[N]) (hV : ∀ c, V c ∈ G.carrier) (j : ℕ) :
    LatticeKappa.IsGField G (layerConfig S V j) := by
  intro i x
  by_cases hc : SequenceIndex.IsLayerBond S (j, levelPoint S j x, i)
  · simpa only [layerConfig, dite_eq_left hc] using hV ⟨_, hc⟩
  · simpa only [layerConfig, dite_eq_right hc] using G.carrier.one_mem

private theorem dataExtension_dataAtLevel_on_layer {N : ℕ} (S : SeqDom)
    (V : LBond S → GLN[N]) (j : ℕ) (i : Fin 4) (x : Level[S, j])
    (hc : SequenceIndex.IsLayerBond S (j, levelPoint S j x, i)) :
    dataAtLevel S V j i x = layerConfig S V j i x := by
  cases j with
  | zero => rfl
  | succ j => simp only [dataAtLevel, layerConfig, dite_eq_left hc]

/-- The one-step level field on a selected outer block reads the lower-layer
data, so every plaquette of the block satisfies the boundary bound. -/
theorem dataExtension_outerBlock_plaquettes {N : ℕ} (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) (y : Level[S, j + 1])
    (hyOut : levelPoint S (j + 1) y ∉ S.Ω (j + 1))
    (hyNear : levelPoint S (j + 1) y ∈
      dataExtensionNear S (S.Ω (j + 1)) (3 * sp S.L S.k (j + 1)))
    (V : LBond (S.truncate (j + 1)) → GLN[N]) (ε₁ : ℝ) (hε : 0 ≤ ε₁)
    (hP : ∀ i k x, IsDataPlaquette (S.truncate (j + 1)) j i k x →
      (∃ a b, levelPoint S j (dataCorner S j i k x a b) ∈ dataExtensionBoundary S (j + 1)) →
      hs ((plaq (dataAtLevel (S.truncate (j + 1)) V j) i k x : Mat[N]) - 1) ≤ ε₁) :
    PlaqBoundHS (layerConfig (S.truncate (j + 1)) V j)
      (RetainedCloseTransports.block (up (hS S) S.mT S.k j y) (hS S)) ε₁ := by
  let upper := S.truncate (j + 1)
  let B := RetainedCloseTransports.block (up (hS S) S.mT S.k j y) (hS S)
  change ∀ i k (x : Level[S, j]), PlaqIn B i k x →
    hs ((plaq (layerConfig upper V j) i k x : Mat[N]) - 1) ≤ ε₁
  intro i k x hx
  by_cases hik : i = k
  · subst k
    rw [plaq_self (U := layerConfig upper V j) i x, Units.val_one, sub_self, RegularAverages.hs_zero']
    exact hε
  have hRegion {z : Level[S, j]} (hz : z ∈ B) :=
    dataExtension_outerLevelBlock S hj hRM y hyOut hyNear hz
  have hBond (μ : Fin 4) (z : Level[S, j]) (hz : z ∈ B) (hplus : z + unit _ μ ∈ B) :
      SequenceIndex.IsLayerBond upper (j, levelPoint S j z, μ) := by
    apply (dataExtension_bond_below_truncation S (j + 1) _ (Nat.lt_succ_self j)).mpr
    have hStep := RetainedInteriorStraddling.levelPoint_step S hj.le z μ
    exact ⟨hj.le, levelPoint_mem_lattice S hj.le z, Or.inl (hRegion hz).1,
      (hRegion hz).2.1, hStep ▸ (hRegion hplus).2.1⟩
  have hCorners (a b : Bool) : dataCorner S j i k x a b ∈ B := by
    cases a <;> cases b
    · simpa only [dataCorner, Bool.false_eq_true, ite_false, add_zero] using hx.1
    · simpa only [dataCorner, Bool.false_eq_true, ite_false, ite_true, add_zero] using hx.2.2.1
    · simpa only [dataCorner, Bool.false_eq_true, ite_false, ite_true, add_zero] using hx.2.1
    · simpa only [dataCorner, ite_true] using hx.2.2.2
  have hData : IsDataPlaquette upper j i k x := by
    refine ⟨hj.le, hik, ⟨false, false, ?_⟩, fun a b => ?_⟩
    · rw [S.truncate_Ω_of_le (Nat.le_succ j)]
      exact (hRegion (hCorners false false)).1
    · rw [S.truncate_Ω_of_le (le_refl (j + 1))]
      exact (hRegion (hCorners a b)).2.1
  have hNear : ∃ a b, levelPoint S j (dataCorner S j i k x a b) ∈
      dataExtensionBoundary S (j + 1) := ⟨false, false, (hRegion (hCorners false false)).2.2⟩
  have hCross : x + unit _ k + unit _ i ∈ B := by
    rw [add_assoc, add_comm (unit _ k) (unit _ i), ← add_assoc]
    exact hx.2.2.2
  have hPlaqEq : plaq (dataAtLevel upper V j) i k x = plaq (layerConfig upper V j) i k x :=
    SmallPlaquettes.plaq_congr _ _ i k x
      (dataExtension_dataAtLevel_on_layer upper V j i x (hBond i x hx.1 hx.2.1))
      (dataExtension_dataAtLevel_on_layer upper V j k (x + unit _ i) (hBond k _ hx.2.1 hx.2.2.2))
      (dataExtension_dataAtLevel_on_layer upper V j i (x + unit _ k) (hBond i _ hx.2.2.1 hCross))
      (dataExtension_dataAtLevel_on_layer upper V j k x (hBond k x hx.1 hx.2.2.1))
  rw [← hPlaqEq]
  exact hP i k x hData hNear

/-- Scaled plaquette smallness on one block puts its actual mean transports
in the group and in their covariance chart. -/
theorem dataExtension_block_mean {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {n : ℕ} [NeZero n] (V : Config N n), LatticeKappa.IsGField G V →
      ∀ (y : Site n) (ε₁ : ℝ), 0 ≤ ε₁ → ε₁ ≤ ε →
      PlaqBoundHS V (RetainedCloseTransports.block y h) ε₁ →
      ∀ x : Pts h, trans V y h x ∈ G.carrier ∧ ∀ i, ‖expsG V y h x i‖ ≤ 1 / 512 := by
  obtain ⟨rG, hrG, hGroup, _⟩ := G_radius G hGc
  let C := 6 * (h : ℝ)^2 * Real.sqrt N
  let r := min rG (1 / 4096)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hr : 0 < r := lt_min hrG (by norm_num)
  refine ⟨r / (C + 1), div_pos hr (by positivity), ?_⟩
  intro n _ V hV y ε₁ hε₁ hε hP x
  let β := Real.sqrt N * ε₁
  have hβ : 0 ≤ β := mul_nonneg (Real.sqrt_nonneg _) hε₁
  have hOp : PlaqBound V (RetainedCloseTransports.block y h) β := fun μ ν z _ hz =>
    (opNorm_le_sqrt_mul_hs _).trans
      (mul_le_mul_of_nonneg_left (hP μ ν z hz) (Real.sqrt_nonneg _))
  have hBudget : C * ε₁ ≤ r := calc
    _ ≤ ε₁ * (C + 1) := by rw [mul_add, mul_comm C ε₁, mul_one]; exact le_add_of_nonneg_right hε₁
    _ ≤ r := (le_div_iff₀ (by positivity)).mp hε
  have hQuot (i : Fin (nG h x)) : ‖(quotG V y h x i : Mat[N]) - 1‖ ≤ r := by
    have hPair := paths_pair_bound hV.gauge hβ hOp _ (AxialReference.inM_zero h) (offP_inM h x)
      (AxialReference.natAbs_le (offP_inM h x)) (ordG h x (enumG h x i)) (ordG h x (firstG h x))
      (ordG_perm h x _) (ordG_perm h x _)
    change ‖(quotG V y h x i : Mat[N]) - 1‖ ≤ _ at hPair
    exact hPair.trans (by simpa only [C, β, mul_assoc] using hBudget)
  refine ⟨hGroup hV (fun i => (hQuot i).trans (min_le_left _ _)), fun i => ?_⟩
  have hExp := RetainedAdmissiblePair.expsG_bound_of_quot hr.le (min_le_right _ _) hQuot
  exact (norm_le_pi_norm _ i).trans (hExp.trans
    ((mul_le_mul_of_nonneg_left (min_le_right rG (1 / 4096)) (by norm_num)).trans (by norm_num)))

/-- The coarse centre of an outer block selected for normalisation. -/
def dataExtensionSelected (S : SeqDom) (j : ℕ) (y : Level[S, j + 1]) : Prop :=
  levelPoint S (j + 1) y ∉ S.Ω (j + 1) ∧
    levelPoint S (j + 1) y ∈ dataExtensionNear S (S.Ω (j + 1)) (3 * sp S.L S.k (j + 1))

/-- The actual mean transport in each selected block, read as a gauge on the
preceding lattice. -/
def dataExtensionLevelGauge {N : ℕ} (S : SeqDom) (j : ℕ)
    (V : LBond (S.truncate (j + 1)) → GLN[N]) (x : Level[S, j]) : GLN[N] := by
  classical
  let y := parent S j x
  exact if dataExtensionSelected S j y then
    trans (layerConfig (S.truncate (j + 1)) V j) (up (hS S) S.mT S.k j y)
      (hS S) (parentCoordinate S j x)
    else 1

/-- Extend the lower-lattice gauge by the identity to the fine lattice. -/
def dataExtensionGauge {N : ℕ} (S : SeqDom) (j : ℕ)
    (V : LBond (S.truncate (j + 1)) → GLN[N]) (x : Site (SequenceAverages.N0 S)) : GLN[N] := by
  classical
  exact if S.ef x ∈ S.TL j then dataExtensionLevelGauge S j V (crd S j (S.ef x)) else 1

theorem dataExtensionLevelGauge_child {N : ℕ} (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (V : LBond (S.truncate (j + 1)) → GLN[N]) (y : Level[S, j + 1])
    (hy : dataExtensionSelected S j y) (p : Pts (hS S)) :
    dataExtensionLevelGauge S j V (ofs (up (hS S) S.mT S.k j y) (offP (hS S) p)) =
      trans (layerConfig (S.truncate (j + 1)) V j) (up (hS S) S.mT S.k j y) (hS S) p := by
  unfold dataExtensionLevelGauge
  rw [parent_of_child S hj y _ (offP_inM _ p), parentCoordinate_child S hj y p, ite_eq_left hy]

theorem dataExtensionLevelGauge_centre {N : ℕ} (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (V : LBond (S.truncate (j + 1)) → GLN[N]) (y : Level[S, j + 1]) :
    dataExtensionLevelGauge S j V (up (hS S) S.mT S.k j y) = 1 := by
  by_cases hy : dataExtensionSelected S j y
  · have h := dataExtensionLevelGauge_child S hj V y hy (ctr (hS S))
    rw [offP_ctr, ofs_zero] at h
    exact h.trans (blockTransport_at_centre .mean _ _ _)
  · have hp : parent S j (up (hS S) S.mT S.k j y) = y := by
      simpa only [ofs_zero] using parent_of_child S hj y 0 (AxialReference.inM_zero (hS S))
    unfold dataExtensionLevelGauge
    rw [hp, ite_eq_right hy]

theorem dataExtensionGauge_at_level {N : ℕ} (S : SeqDom) {j : ℕ} (hj : j ≤ S.k)
    (V : LBond (S.truncate (j + 1)) → GLN[N]) (x : Level[S, j]) :
    dataExtensionGauge S j V (crd S 0 (levelPoint S j x)) = dataExtensionLevelGauge S j V x := by
  have hLat := levelPoint_mem_lattice S hj x
  unfold dataExtensionGauge
  rw [ef_crd0 S (T_zero_of_mem S hLat), ite_eq_left hLat,
    RetainedInteriorStraddling.levelCoordinates S hj x]

/-- The fine gauge is the identity off the selected outer blocks. -/
theorem dataExtensionGauge_outside {N : ℕ} (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (V : LBond (S.truncate (j + 1)) → GLN[N]) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∉ dataExtensionGaugeSites S j) : dataExtensionGauge S j V x = 1 := by
  unfold dataExtensionGauge
  by_cases hLat : S.ef x ∈ S.TL j
  · rw [ite_eq_left hLat]
    let z := crd S j (S.ef x)
    let y := levelPoint S (j + 1) (parent S j z)
    have hySel : ¬ dataExtensionSelected S j (parent S j z) := by
      intro hy
      have hCell := parent_cell S hj z
      rw [levelPoint_crd S hj.le hLat] at hCell
      exact hx ⟨hLat, y, levelPoint_mem_lattice S hj.succ_le _, hy.1, hy.2,
        S.mem_Δy.mpr ⟨hCell, T_zero_of_mem S hLat⟩⟩
    change dataExtensionLevelGauge S j V z = 1
    simp only [dataExtensionLevelGauge, ite_eq_right hySel]
  · exact ite_eq_right hLat

/-- The fine gauge fixes every site of the coarser lattice. -/
theorem dataExtensionGauge_coarse_fixed {N : ℕ} (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (V : LBond (S.truncate (j + 1)) → GLN[N]) {x : Site (SequenceAverages.N0 S)}
    (hx : S.ef x ∈ S.TL (j + 1)) : dataExtensionGauge S j V x = 1 := by
  let y := crd S (j + 1) (S.ef x)
  let z := up (hS S) S.mT S.k j y
  have he : levelPoint S j z = S.ef x :=
    (levelPoint_up S hj y).trans (levelPoint_crd S hj.succ_le hx)
  have hf : (crd S 0 (levelPoint S j z)) = x := by
    apply (Lattices.emb_injective S.Lpos (N0_eq S) : Function.Injective S.ef)
    exact (ef_crd0 S (T_zero_of_mem S (levelPoint_mem_lattice S hj.le z))).trans he
  rw [← hf, dataExtensionGauge_at_level S hj.le]
  exact dataExtensionLevelGauge_centre S hj V y

end

end CoreLean.RetainedVariational
