module

public import CoreLean.RetainedDataExtensionStatement
public import CoreLean.RetainedAdmissiblePairChartBounds
public import CoreLean.RetainedVariationalDataCovariance
public import CoreLean.RetainedInteriorAverages

@[expose] public section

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

private theorem dataExtension_oldRegion_plaquettes {N : ℕ} (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (B : Set (Level[S, j]))
    (hRegion : ∀ {z : Level[S, j]}, z ∈ B →
      levelPoint S j z ∈ S.Ω j ∧ levelPoint S j z ∉ S.Ω (j + 1) ∧
        levelPoint S j z ∈ dataExtensionBoundary S (j + 1))
    (V : LBond (S.truncate (j + 1)) → GLN[N]) (ε₁ : ℝ) (hε : 0 ≤ ε₁)
    (hP : ∀ i k x, IsDataPlaquette (S.truncate (j + 1)) j i k x →
      (∃ a b, levelPoint S j (dataCorner S j i k x a b) ∈ dataExtensionBoundary S (j + 1)) →
      hs ((plaq (dataAtLevel (S.truncate (j + 1)) V j) i k x : Mat[N]) - 1) ≤ ε₁) :
    PlaqBoundHS (layerConfig (S.truncate (j + 1)) V j) B ε₁ := by
  let upper := S.truncate (j + 1)
  change ∀ i k (x : Level[S, j]), PlaqIn B i k x →
    hs ((plaq (layerConfig upper V j) i k x : Mat[N]) - 1) ≤ ε₁
  intro i k x hx
  by_cases hik : i = k
  · subst k
    rw [plaq_self (U := layerConfig upper V j) i x, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
    exact hε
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
  exact dataExtension_oldRegion_plaquettes S hj _
    (fun {_} hz => dataExtension_outerLevelBlock S hj hRM y hyOut hyNear hz)
    V ε₁ hε hP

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

/-- Both endpoints of a bond in an earlier layer lie outside the gauge's
support, so its prescribed data are unchanged. -/
theorem dataExtensionGauge_earlier_data {N : ℕ} (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (V : LBond (S.truncate (j + 1)) → GLN[N]) (c : LBond (S.truncate (j + 1))) (hc : c.scale < j) :
    gaugeLayerData (S.truncate (j + 1)) V (dataExtensionGauge S j V) c = V c := by
  let upper := S.truncate (j + 1)
  let y := c.val.2.1
  let z := S.bend c.scale y c.val.2.2
  have hStep : y + step upper c.scale c.val.2.2 = z :=
    (SFBounds.bend_eq_step S c.scale y c.val.2.2).symm
  have hΩ : upper.Ω (c.scale + 1) = S.Ω (c.scale + 1) :=
    S.truncate_Ω_of_le (Nat.le_trans hc.succ_le j.le_succ)
  have hy : y ∉ S.Ω j := by
    have hyOut : y ∉ upper.Ω (c.scale + 1) := c.property.2.2.2.1
    rw [hΩ] at hyOut
    exact fun hy => hyOut (S.Ω_anti hc.succ_le hy)
  have hz : z ∉ S.Ω j := by
    have hzOut : y + step upper c.scale c.val.2.2 ∉ upper.Ω (c.scale + 1) := c.property.2.2.2.2
    rw [hStep, hΩ] at hzOut
    exact fun hz => hzOut (S.Ω_anti hc.succ_le hz)
  have hFixed (p : Torus[S]) (hp : p ∈ S.TL 0) (hpOut : p ∉ S.Ω j) :
      dataExtensionGauge S j V (crd S 0 p) = 1 := by
    apply dataExtensionGauge_outside S hj V
    intro hpSites
    obtain ⟨_, y', hyLat, hyOut, hyNear, hpBlock⟩ := hpSites
    rw [ef_crd0 S hp] at hpBlock
    exact hpOut (dataExtension_outerBlock S hj hRM hyLat hyOut hyNear hpBlock).1
  have hyLat : y ∈ S.TL c.scale := c.property.2.1
  have hzLat : z ∈ S.TL c.scale := S.bend_mem hyLat c.val.2.2
  change dataExtensionGauge S j V (crd S 0 y) * V c *
      (dataExtensionGauge S j V (crd S 0 z))⁻¹ = V c
  rw [hFixed y (T_zero_of_mem S hyLat) hy, hFixed z (T_zero_of_mem S hzLat) hz, one_mul,
    _root_.inv_one, mul_one]

/-- The explicit outer-block gauge is group-valued and makes the mean
transports of all the selected blocks trivial. Its cutoff is uniform in
the fine torus and the truncation index. -/
theorem retained_dataExtension_gauge {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) :
    ∃ εGauge : ℝ, 0 < εGauge ∧ ∀ (S : SeqDom), hS S = h →
    ∀ (j : ℕ), j < S.k → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (V : LBond (S.truncate (j + 1)) → GLN[N]), (∀ c, V c ∈ G.carrier) →
    ∀ ε₁ : ℝ, 0 ≤ ε₁ → ε₁ ≤ εGauge →
    (∀ i k x, IsDataPlaquette (S.truncate (j + 1)) j i k x →
      (∃ a b, levelPoint S j (dataCorner S j i k x a b) ∈ dataExtensionBoundary S (j + 1)) →
      hs ((plaq (dataAtLevel (S.truncate (j + 1)) V j) i k x : Mat[N]) - 1) ≤ ε₁) →
    (∀ x, dataExtensionGauge S j V x ∈ G.carrier) ∧
    ∀ (y : Level[S, j + 1]), dataExtensionSelected S j y →
      ∀ p : Pts (hS S), trans ((layerConfig (S.truncate (j + 1)) V j).gauge
        (dataExtensionLevelGauge S j V)) (up (hS S) S.mT S.k j y) (hS S) p = 1 := by
  obtain ⟨εGauge, hεGauge, hMean⟩ := dataExtension_block_mean G hGc h
  refine ⟨εGauge, hεGauge, ?_⟩
  intro S hSh j hj hRM V hV ε₁ hε₁ hε hP
  subst h
  let U := layerConfig (S.truncate (j + 1)) V j
  let v := dataExtensionLevelGauge S j V
  have hU : LatticeKappa.IsGField G U :=
    dataExtension_layerConfig_mem G (S.truncate (j + 1)) V hV j
  have hBlock (y : Level[S, j + 1]) (hy : dataExtensionSelected S j y) (p : Pts (hS S)) :
      trans U (up (hS S) S.mT S.k j y) (hS S) p ∈ G.carrier ∧
        ∀ i, ‖expsG U (up (hS S) S.mT S.k j y) (hS S) p i‖ ≤ 1 / 512 :=
    hMean U hU _ ε₁ hε₁ hε (dataExtension_outerBlock_plaquettes S hj hRM y hy.1 hy.2 V ε₁ hε₁ hP) p
  have hv (x : Level[S, j]) : v x ∈ G.carrier := by
    by_cases hx : dataExtensionSelected S j (parent S j x)
    · simpa only [v, dataExtensionLevelGauge, ite_eq_left hx] using
        (hBlock (parent S j x) hx (parentCoordinate S j x)).1
    · simp only [v, dataExtensionLevelGauge, ite_eq_right hx]
      exact G.carrier.one_mem
  constructor
  · intro x
    by_cases hx : S.ef x ∈ S.TL j
    · simpa only [dataExtensionGauge, ite_eq_left hx] using hv (crd S j (S.ef x))
    · simp only [dataExtensionGauge, ite_eq_right hx]
      exact G.carrier.one_mem
  · intro y hy p
    let z := up (hS S) S.mT S.k j y
    have hc : v z = 1 := dataExtensionLevelGauge_centre S hj V y
    have hp : v (ofs z (offP (hS S) p)) = trans U z (hS S) p :=
      dataExtensionLevelGauge_child S hj V y hy p
    have hCov := RetainedChainTransport.blockTransport_unitary_covariant .mean U v z (hS S) p
      (G.unitary _ (hv z)) (fun _ => (hBlock y hy p).2)
    change trans (U.gauge v) z (hS S) p = v z * trans U z (hS S) p *
      (v (ofs z (offP (hS S) p)))⁻¹ at hCov
    rw [hc, hp, one_mul, mul_inv_cancel] at hCov
    exact hCov

/-- The lower data keep each old layer bond in the outer-block gauge.
New bonds read the straight extension of the last-layer data. -/
def dataExtensionLowerData {N : ℕ} (S : SeqDom) (j : ℕ)
    (V : LBond (S.truncate (j + 1)) → GLN[N])
    (u : Site (SequenceAverages.N0 S) → GLN[N]) (c : LBond (S.truncate j)) : GLN[N] := by
  classical
  let upper := S.truncate (j + 1)
  exact if hc : SequenceIndex.IsLayerBond upper c.val then
    gaugeLayerData upper V u ⟨c.val, hc⟩
  else
    RetainedChainTransport.straightExtension (hS S) S.mT S.k (j + 1)
      (layerConfig upper V (j + 1)) j c.val.2.2 (crd S j c.val.2.1)

theorem dataExtensionLowerData_old {N : ℕ} (S : SeqDom) (j : ℕ)
    (V : LBond (S.truncate (j + 1)) → GLN[N])
    (u : Site (SequenceAverages.N0 S) → GLN[N])
    (c : LBond (S.truncate (j + 1))) (hc : c.scale ≤ j) :
    dataExtensionLowerData S j V u (dataExtensionLowerBond S j c hc) =
      gaugeLayerData (S.truncate (j + 1)) V u c := by
  rcases c with ⟨q, hq⟩
  unfold dataExtensionLowerData
  dsimp only [dataExtensionLowerBond_val]
  split
  · rfl
  · rename_i hMissing
    exact (hMissing hq).elim

theorem dataExtensionLowerData_mem {N : ℕ} (G : GaugeGroup N) (S : SeqDom) (j : ℕ)
    (V : LBond (S.truncate (j + 1)) → GLN[N]) (hV : ∀ c, V c ∈ G.carrier)
    (u : Site (SequenceAverages.N0 S) → GLN[N]) (hu : ∀ x, u x ∈ G.carrier)
    (c : LBond (S.truncate j)) : dataExtensionLowerData S j V u c ∈ G.carrier := by
  unfold dataExtensionLowerData
  dsimp only
  split
  · unfold gaugeLayerData
    exact G.carrier.mul_mem (G.carrier.mul_mem (hu _) (hV _)) (G.carrier.inv_mem (hu _))
  · unfold RetainedChainTransport.straightExtension
    split
    · exact G.carrier.one_mem
    · exact dataExtension_layerConfig_mem G (S.truncate (j + 1)) V hV (j + 1) _ _

private theorem dataExtension_shared_bond (S : SeqDom) {j l : ℕ} (hl : l ≤ j)
    (hj : j < S.k) (y : Torus[S]) (i : Fin 4)
    (hout : l < j ∨ y ∉ S.Ω (j + 1) ∧ y + step S l i ∉ S.Ω (j + 1)) :
    SequenceIndex.IsLayerBond (S.truncate j) (l, y, i) ↔
      SequenceIndex.IsLayerBond (S.truncate (j + 1)) (l, y, i) := by
  by_cases hlt : l < j
  · exact (dataExtension_bond_below_truncation S j _ hlt).trans
      (dataExtension_bond_below_truncation S (j + 1) _ (Nat.lt_succ_of_le hl)).symm
  have hEq : l = j := le_antisymm hl (Nat.le_of_not_gt hlt)
  subst l
  have hEnds := hout.resolve_left (Nat.lt_irrefl j)
  refine (dataExtension_bond_at_truncation S j hj.le y i).trans ?_
  refine Iff.trans ?_ (dataExtension_bond_below_truncation S (j + 1) _ (Nat.lt_succ_self j)).symm
  constructor
  · intro h
    exact ⟨hj.le, h.1, h.2, hEnds.1, hEnds.2⟩
  · intro h
    exact ⟨h.2.1, h.2.2.1⟩

private theorem dataExtension_layerConfig_agrees {N : ℕ} (S : SeqDom) {j l : ℕ}
    (hl : l ≤ j) (hj : j < S.k) (V : LBond (S.truncate (j + 1)) → GLN[N])
    (u : Site (SequenceAverages.N0 S) → GLN[N]) (i : Fin 4) (x : Level[S, l])
    (hout : l < j ∨
      levelPoint S l x ∉ S.Ω (j + 1) ∧ levelPoint S l (x + unit _ i) ∉ S.Ω (j + 1)) :
    layerConfig (S.truncate j) (dataExtensionLowerData S j V u) l i x =
      layerConfig (S.truncate (j + 1)) (gaugeLayerData (S.truncate (j + 1)) V u) l i x := by
  classical
  have hStep := RetainedInteriorStraddling.levelPoint_step S (hl.trans hj.le) x i
  have hShared := dataExtension_shared_bond S hl hj (levelPoint S l x) i
    (by simpa only [← hStep] using hout)
  let q := (l, levelPoint S l x, i)
  change SequenceIndex.IsLayerBond (S.truncate j) q ↔
    SequenceIndex.IsLayerBond (S.truncate (j + 1)) q at hShared
  change
    (if h : SequenceIndex.IsLayerBond (S.truncate j) q then dataExtensionLowerData S j V u ⟨q, h⟩ else 1) =
      (if h : SequenceIndex.IsLayerBond (S.truncate (j + 1)) q then
        gaugeLayerData (S.truncate (j + 1)) V u ⟨q, h⟩ else 1)
  split
  · rename_i hLower
    have hOld := hShared.mp hLower
    let c : LBond (S.truncate (j + 1)) := ⟨q, hOld⟩
    have hScale : c.scale ≤ j := hl
    rw [dite_eq_left hOld]
    exact dataExtensionLowerData_old S j V u c hScale
  · rename_i hLower
    rw [dite_eq_right (fun hOld => hLower (hShared.mpr hOld))]

private theorem dataExtension_dataAtLevel_agrees {N : ℕ} (S : SeqDom) {j l : ℕ}
    (hl : l ≤ j) (hj : j < S.k) (V : LBond (S.truncate (j + 1)) → GLN[N])
    (u : Site (SequenceAverages.N0 S) → GLN[N]) (i : Fin 4) (x : Level[S, l])
    (hout : l < j ∨
      levelPoint S l x ∉ S.Ω (j + 1) ∧ levelPoint S l (x + unit _ i) ∉ S.Ω (j + 1)) :
    dataAtLevel (S.truncate j) (dataExtensionLowerData S j V u) l i x =
      dataAtLevel (S.truncate (j + 1)) (gaugeLayerData (S.truncate (j + 1)) V u) l i x := by
  classical
  have hLayer := dataExtension_layerConfig_agrees S hl hj V u i x hout
  cases l with
  | zero => exact hLayer
  | succ l =>
    have hStep := RetainedInteriorStraddling.levelPoint_step S (hl.trans hj.le) x i
    have hShared := dataExtension_shared_bond S hl hj (levelPoint S (l + 1) x) i
      (by simpa only [← hStep] using hout)
    let q := (l + 1, levelPoint S (l + 1) x, i)
    change SequenceIndex.IsLayerBond (S.truncate j) q ↔
      SequenceIndex.IsLayerBond (S.truncate (j + 1)) q at hShared
    by_cases hLower : SequenceIndex.IsLayerBond (S.truncate j) q
    · have hOld := hShared.mp hLower
      rw [dataExtension_dataAtLevel_on_layer (S.truncate j) _ (l + 1) i x hLower,
        dataExtension_dataAtLevel_on_layer (S.truncate (j + 1)) _ (l + 1) i x hOld]
      exact hLayer
    · have hOld : ¬ SequenceIndex.IsLayerBond (S.truncate (j + 1)) q :=
        fun h => hLower (hShared.mpr h)
      have hPrevious : layerConfig (S.truncate j) (dataExtensionLowerData S j V u) l =
          layerConfig (S.truncate (j + 1)) (gaugeLayerData (S.truncate (j + 1)) V u) l := by
        funext μ z
        exact dataExtension_layerConfig_agrees S (Nat.le_of_lt (Nat.lt_of_succ_le hl)) hj
          V u μ z (Or.inl (Nat.lt_of_succ_le hl))
      let low := S.truncate j
      let high := S.truncate (j + 1)
      let logUnit := fun W : GLN[N] => LogM (W : Mat[N])
      change
        (if h : SequenceIndex.IsLayerBond low q then dataExtensionLowerData S j V u ⟨q, h⟩ else
          Mcfg (hS S) S.mT S.k (fun _ => True) logUnit l
            (layerConfig low (dataExtensionLowerData S j V u) l) i x) =
          (if h : SequenceIndex.IsLayerBond high q then gaugeLayerData high V u ⟨q, h⟩ else
            Mcfg (hS S) S.mT S.k (fun _ => True) logUnit l
              (layerConfig high (gaugeLayerData high V u) l) i x)
      rw [dite_eq_right hLower, dite_eq_right hOld]
      exact congrArg (fun A => Mcfg (hS S) S.mT S.k (fun _ => True)
        (fun W : GLN[N] => LogM (W : Mat[N])) l A i x) hPrevious

/-- A data plaquette with all four corners outside the removed domain is an
old plaquette, conjugated by the chosen gauge. -/
theorem dataExtension_outer_data_plaquette {N : ℕ} [NeZero N] (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (V : LBond (S.truncate (j + 1)) → GLN[N])
    (u : Site (SequenceAverages.N0 S) → GLN[N]) (l : ℕ) (i k : Fin 4) (x : Level[S, l])
    (hData : IsDataPlaquette (S.truncate j) l i k x)
    (hOut : ∀ a b, levelPoint S l (dataCorner S l i k x a b) ∉ S.Ω (j + 1)) :
    IsDataPlaquette (S.truncate (j + 1)) l i k x ∧
    let uₓ := u (crd S 0 (levelPoint S l x))
    plaq (dataAtLevel (S.truncate j) (dataExtensionLowerData S j V u) l) i k x =
      uₓ * plaq (dataAtLevel (S.truncate (j + 1)) V l) i k x * uₓ⁻¹ := by
  obtain ⟨hk, hik, ⟨a, b, hIn⟩, hNext⟩ := hData
  have hl : l ≤ j := by
    by_contra! h
    rw [S.truncate_Ω_of_lt h] at hIn
    exact Set.notMem_empty _ hIn
  have hOld : IsDataPlaquette (S.truncate (j + 1)) l i k x := by
    refine ⟨hk, hik, ⟨a, b, ?_⟩, fun a' b' => ?_⟩
    · rw [S.truncate_Ω_of_le hl] at hIn
      rw [S.truncate_Ω_of_le (hl.trans j.le_succ)]
      exact hIn
    · by_cases hlt : l < j
      · have h := hNext a' b'
        rw [S.truncate_Ω_of_le hlt] at h
        rw [S.truncate_Ω_of_le (Nat.succ_le_succ hl)]
        exact h
      · have he : l = j := le_antisymm hl (Nat.le_of_not_gt hlt)
        subst l
        rw [S.truncate_Ω_of_le (le_refl (j + 1))]
        exact hOut a' b'
  refine ⟨hOld, ?_⟩
  dsimp only
  have hOrigin : levelPoint S l x ∉ S.Ω (j + 1) := by
    simpa only [dataCorner, Bool.false_eq_true, ite_false, add_zero] using hOut false false
  have hI : levelPoint S l (x + unit _ i) ∉ S.Ω (j + 1) := by
    simpa only [dataCorner, Bool.false_eq_true, ite_true, ite_false, add_zero] using hOut true false
  have hK : levelPoint S l (x + unit _ k) ∉ S.Ω (j + 1) := by
    simpa only [dataCorner, Bool.false_eq_true, ite_true, ite_false, add_zero] using hOut false true
  have hIK : levelPoint S l (x + unit _ i + unit _ k) ∉ S.Ω (j + 1) := by
    simpa only [dataCorner, ite_true] using hOut true true
  have hKI : levelPoint S l (x + unit _ k + unit _ i) ∉ S.Ω (j + 1) := by
    rw [add_assoc, add_comm (unit _ k) (unit _ i), ← add_assoc]
    exact hIK
  have hEq := SmallPlaquettes.plaq_congr _ _ i k x
    (dataExtension_dataAtLevel_agrees S hl hj V u i x (Or.inr ⟨hOrigin, hI⟩))
    (dataExtension_dataAtLevel_agrees S hl hj V u k (x + unit _ i) (Or.inr ⟨hI, hIK⟩))
    (dataExtension_dataAtLevel_agrees S hl hj V u i (x + unit _ k) (Or.inr ⟨hK, hKI⟩))
    (dataExtension_dataAtLevel_agrees S hl hj V u k x (Or.inr ⟨hOrigin, hK⟩))
  exact hEq.trans (dataPlaquette_gauge (S.truncate (j + 1)) V u hRM l i k x hOld)

theorem dataExtension_coarseCentre (S : SeqDom) (j : ℕ) (x : Level[S, j]) :
    RetainedChainTransport.coarseCentre (hS S) S.mT S.k j (j + 1) x = parent S j x := by
  have hHalf : Blocks.half (2 * hS S + 1) (j + 1 - j) = hS S := by
    simp only [Nat.add_sub_cancel_left, Blocks.half, pow_one]
    omega
  funext i
  change (Contracted.Grid.Kz (Blocks.half (2 * hS S + 1) (j + 1 - j)) (x i).val :
    ZMod (nn (hS S) S.mT S.k (j + 1))) = _
  rw [hHalf]
  rfl

private theorem dataExtension_parent_diagonal (S : SeqDom) (j : ℕ) (x : Level[S, j])
    {i k : Fin 4} (hik : i ≠ k) :
    parent S j (x + unit _ i + unit _ k) =
      parent S j (x + unit _ i) + parent S j (x + unit _ k) - parent S j x := by
  funext μ
  have sameCoordinate {p q : Level[S, j]} (h : p μ = q μ) :
      parent S j p μ = parent S j q μ := by simp only [parent, h]
  simp only [Pi.add_apply, Pi.sub_apply]
  by_cases hi : μ = i
  · have hk : μ ≠ k := fun he => hik (hi.symm.trans he)
    have h1 : parent S j (x + unit _ i + unit _ k) μ = parent S j (x + unit _ i) μ :=
      sameCoordinate (by simp only [Pi.add_apply, unit, Pi.single_eq_of_ne hk, add_zero])
    have h2 : parent S j (x + unit _ k) μ = parent S j x μ :=
      sameCoordinate (by simp only [Pi.add_apply, unit, Pi.single_eq_of_ne hk, add_zero])
    rw [h1, h2, add_sub_cancel_right]
  · have he : (x + unit _ i + unit _ k : Level[S, j]) μ = (x + unit _ k : Level[S, j]) μ := by
      simp only [Pi.add_apply, unit, Pi.single_eq_of_ne hi, add_zero]
    have h0 : parent S j (x + unit _ i) μ = parent S j x μ :=
      sameCoordinate (by simp only [Pi.add_apply, unit, Pi.single_eq_of_ne hi, add_zero])
    rw [sameCoordinate he, h0]
    abel

/-- A fine plaquette of a one-step straight extension is either trivial or
the plaquette on its four parent sites. -/
theorem dataExtension_straight_plaquette {N : ℕ} (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (Z : Config N (nn (hS S) S.mT S.k (j + 1))) {i k : Fin 4} (hik : i ≠ k)
    (x : Level[S, j]) :
    let W := RetainedChainTransport.straightExtension (hS S) S.mT S.k (j + 1) Z j
    (parent S j (x + unit _ i) = parent S j x ∨ parent S j (x + unit _ k) = parent S j x) ∧
      plaq W i k x = 1 ∨
    (parent S j (x + unit _ i) = parent S j x + unit _ i ∧
      parent S j (x + unit _ k) = parent S j x + unit _ k) ∧
      plaq W i k x = plaq Z i k (parent S j x) := by
  intro W
  let f := parent S j
  let y := f x
  have hY : f x = y := rfl
  have hW (μ : Fin 4) (z : Level[S, j]) :
      W μ z = if f z = f (z + unit _ μ) then 1 else Z μ (f z) := by
    simp only [W, RetainedChainTransport.straightExtension, dataExtension_coarseCentre, f]
  have hDiag : f (x + unit _ i + unit _ k) =
      f (x + unit _ i) + f (x + unit _ k) - y :=
    dataExtension_parent_diagonal S j x hik
  have hSwap : x + unit _ k + unit _ i = x + unit _ i + unit _ k := by abel
  by_cases hi : f (x + unit _ i) = y
  · left
    refine ⟨Or.inl hi, ?_⟩
    have hTop : f (x + unit _ i + unit _ k) = f (x + unit _ k) := by
      rw [hDiag, hi]
      abel
    rw [plaq_eq, hW, hW, hW, hW, hSwap, hTop, hi]
    by_cases hk : y = f (x + unit _ k) <;> simp [hk, y]
  by_cases hk : f (x + unit _ k) = y
  · left
    refine ⟨Or.inr hk, ?_⟩
    have hTop : f (x + unit _ i + unit _ k) = f (x + unit _ i) := by
      rw [hDiag, hk, add_sub_cancel_right]
    rw [plaq_eq, hW, hW, hW, hW, hSwap, hTop, hk, hY]
    have hi' : y ≠ f (x + unit _ i) := Ne.symm hi
    simp only [hi', ite_false, ite_true, mul_one, _root_.inv_one, one_mul,
      mul_inv_cancel]
  have hI := (parent_neighbour S hj x i).resolve_left hi
  have hK := (parent_neighbour S hj x k).resolve_left hk
  change f (x + unit _ i) = y + unit _ i at hI
  change f (x + unit _ k) = y + unit _ k at hK
  have hTop : f (x + unit _ i + unit _ k) = y + unit _ i + unit _ k := by
    rw [hDiag, hI, hK]
    abel
  have hSize : 1 < nn (hS S) S.mT S.k (j + 1) := by
    unfold nn
    exact (by decide : 1 < 2).trans_le (Nat.le_mul_of_pos_right _
      (pow_pos (by omega : 0 < 2 * hS S + 1) _))
  have hI' : y ≠ y + unit _ i := Ne.symm (add_unit_ne hSize y i)
  have hK' : y ≠ y + unit _ k := Ne.symm (add_unit_ne hSize y k)
  have hRight : y + unit _ i ≠ y + unit _ i + unit _ k :=
    Ne.symm (add_unit_ne hSize (y + unit _ i) k)
  have hUpper : y + unit _ k ≠ y + unit _ i + unit _ k := by
    rw [add_right_comm]
    exact Ne.symm (add_unit_ne hSize (y + unit _ k) i)
  right
  refine ⟨⟨hI, hK⟩, ?_⟩
  rw [plaq_eq, hW, hW, hW, hW, hSwap, hTop, hI, hK, hY]
  simp only [hI', hK', hRight, hUpper, ite_false, plaq_eq, y, f]

private theorem dataExtension_normalised_block_bound {N n : ℕ} [NeZero n] {G : GaugeGroup N}
    (h : ℕ) (V : Config N n) (hV : LatticeKappa.IsGField G V) {cax ε₁ : ℝ} (hε : 0 ≤ ε₁)
    (hOne : RetainedAxialSmallness.AxialOneBlockSmallnessAt G h .mean cax)
    (hSmall : (((2 * h + 1 : ℕ) : ℝ)^2 * ε₁) ≤ cax) (y : Site n)
    (hP : PlaqBoundHS V (RetainedCloseTransports.block y h) ε₁)
    (hAx : ∀ p : Pts h, trans V y h p = 1)
    (i : Fin 4) (m : Fin 4 → ℤ) (hm : AxialReference.InM h m)
    (hmPlus : AxialReference.InM h (m + Pi.single i 1)) :
    ‖(V i (ofs y m) : Mat[N]) - 1‖ ≤ 59 * Real.sqrt N * ((((2 * h + 1 : ℕ) : ℝ)^2) * ε₁) := by
  let L : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  let α := L^2 * ε₁
  let W : Config N n := oneC
  have hL : 0 < L := by dsimp only [L]; positivity
  have hEq : α / L^2 = ε₁ := mul_div_cancel_left₀ _ (pow_ne_zero _ hL.ne')
  have hW : LatticeKappa.IsGField G W := fun _ _ => G.carrier.one_mem
  have hW₀ : PlaqBoundHS W (RetainedCloseTransports.block y h) (α / L^2) := by
    rw [hEq]
    intro μ ν z _
    simpa only [W, plaq_eq, oneC, _root_.inv_one, mul_one, Units.val_one, sub_self,
      CoreLean.SupportCont.hs_zero] using hε
  have hP₀ : PlaqBoundHS V (RetainedCloseTransports.block y h) (α / L^2) := by
    rw [hEq]
    exact hP
  have hSame (p : Pts h) : blockTransport .mean V y h p = blockTransport .mean W y h p :=
    (hAx p).trans (trans_oneC y h p).symm
  have hα : 0 ≤ α := mul_nonneg (sq_nonneg L) hε
  let b : Bond n := ⟨ofs y m, i, true⟩
  have hBound : ‖((V.val b * (W.val b)⁻¹ : GLN[N]) : Mat[N]) - 1‖ ≤ 59 * Real.sqrt N * α :=
    hOne (n := n) W V y α hW hV hα hSmall hW₀ hP₀ hSame m i hm hmPlus
  change ‖((V i (ofs y m) * (1 : GLN[N])⁻¹ : GLN[N]) : Mat[N]) - 1‖ ≤ _ at hBound
  rw [_root_.inv_one, mul_one] at hBound
  exact hBound

/-- Axial smallness controls an outer bond entirely in one block using the
one-block estimate. -/
theorem dataExtension_one_block_bond_bound {N : ℕ} [NeZero N] {G : GaugeGroup N}
    (S : SeqDom) {j : ℕ} (hj : j < S.k) (V : Config N (nn (hS S) S.mT S.k j))
    (hV : LatticeKappa.IsGField G V) {cax ε₁ : ℝ} (hε : 0 ≤ ε₁)
    (hOne : RetainedAxialSmallness.AxialOneBlockSmallnessAt G (hS S) .mean cax)
    (hSmall : (S.L : ℝ)^2 * ε₁ ≤ cax) (i : Fin 4) (x : Level[S, j])
    (hParent : parent S j (x + unit _ i) = parent S j x) :
    let y := up (hS S) S.mT S.k j (parent S j x)
    PlaqBoundHS V (RetainedCloseTransports.block y (hS S)) ε₁ →
    (∀ p : Pts (hS S), trans V y (hS S) p = 1) →
    ‖(V i x : Mat[N]) - 1‖ ≤ 59 * Real.sqrt N * ((S.L : ℝ)^2 * ε₁) := by
  intro y hP hAx
  obtain ⟨m, hm, hmPlus, hx⟩ := RetainedInteriorAverages.same_parent_bond_offsets S hj x i hParent
  have hSmall' : (((2 * hS S + 1 : ℕ) : ℝ)^2 * ε₁) ≤ cax := by rwa [← L_eq S]
  have h := dataExtension_normalised_block_bound (hS S) V hV hε hOne hSmall'
    y hP hAx i m hm hmPlus
  rw [← hx, ← L_eq S] at h
  exact h

/-- Four local bond estimates transfer the plaquette bound without information
about the fields away from this plaquette. -/
theorem dataExtension_plaquette_transfer {N n : ℕ} [NeZero N] [NeZero n]
    (U W : Config N n) (i k : Fin 4) (x : Site n) {ε₁ d : ℝ}
    (hUnit : ∀ b ∈ plaqPath i k x, IsU (U.val b) ∧ IsU (W.val b))
    (hDiff : ∀ b ∈ plaqPath i k x, ‖((U.val b * (W.val b)⁻¹ : GLN[N]) : Mat[N]) - 1‖ ≤ d)
    (hW : hs ((plaq W i k x : Mat[N]) - 1) ≤ ε₁) :
    hs ((plaq U i k x : Mat[N]) - 1) ≤ ε₁ + 4 * d := by
  have hHol : ∀ p : List (Bond n), (∀ b ∈ p, IsU (W.val b)) → IsU (W.hol p) := by
    intro p
    induction p with
    | nil => intro _; rw [hol_nil]; exact IsU.one
    | cons b p ih =>
      intro hp
      rw [hol_cons]
      exact (hp b (List.mem_cons_self ..)).mul (ih (fun z hz => hp z (List.mem_cons_of_mem _ hz)))
  have hWP : IsU (plaq W i k x) := hHol _ fun b hb => (hUnit b hb).2
  have h := LatticeKappa.hol_ratio_of_bonds (plaqPath i k x) hUnit hDiff
  change ‖((plaq U i k x * (plaq W i k x)⁻¹ : GLN[N]) : Mat[N]) - 1‖ ≤ 4 * d at h
  rw [LatticeKappa.norm_mul_inv_sub_one'' hWP] at h
  let A : Mat[N] := plaq U i k x
  let B : Mat[N] := plaq W i k x
  change hs (A - 1) ≤ _
  calc
    _ = hs ((A - B) + (B - 1)) := by rw [sub_add_sub_cancel]
    _ ≤ hs (A - B) + hs (B - 1) := hs_add_le _ _
    _ ≤ 4 * d + ε₁ := add_le_add ((hs_le_opNorm (NeZero.pos N) _).trans h) hW
    _ = _ := add_comm _ _

/-- The actual logarithmic average of the straight two-block reference is
the value on its seam. -/
theorem dataExtension_avgM_reference {N n : ℕ} [NeZero n] (G : GaugeGroup N)
    (y : Site n) (h : ℕ) (i : Fin 4) (Z : GLN[N]) (hn : 4 * h + 2 ≤ n) :
    avgM (AxialReference.V0 y h i Z) y i h = Z := by
  let W := AxialReference.V0 y h i Z
  have hNodup (p : Pts h) (Γ : Ords (offP h p)) : (ordG h p Γ).Nodup :=
    (ordG_perm h p Γ).nodup_iff.mpr (by decide)
  have hLoop (p : Pts h) (Γ Γ' : Ords (offP h p)) :
      W.hol (AverageHolo.lpath y i (2 * h + 1) (offP h) (ordG h) p Γ Γ') = 1 := by
    rw [← AverageHolo.loop_eq_hol]
    exact (AxialReference.avg_V0 (y := y) (μ := i) (W := Z) hn G (offP h)
      (offP_inM h) (ordG h) (ordG h) hNodup hNodup).1 p Γ Γ'
  change avgM W y i h = Z
  unfold avgM AverageHolo.avgLogU
  have hβ : AverageHolo.betaLog W y i (2 * h + 1) (offP h) (ordG h) = 0 := by
    simp only [AverageHolo.betaLog, hLoop, Units.val_one, LogM_one, smul_zero, Finset.sum_const_zero]
  rw [hβ, smul_zero, expU_zero, one_mul]
  exact AxialReference.hol_ctilde hn

/-- The average at a coarse bond lies in the group under smallness of
plaquettes in the two endpoint blocks. -/
theorem dataExtension_avgM_mem_on_two_blocks {N : ℕ} [NeZero N]
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {n : ℕ} [NeZero n] (V : Config N n), LatticeKappa.IsGField G V →
    ∀ (y : Site n) (i : Fin 4) (ε₁ : ℝ), 0 ≤ ε₁ → ε₁ ≤ ε →
      PlaqBoundHS V (RetainedAxialSmallness.twoBlocks y h i) ε₁ → avgM V y i h ∈ G.carrier := by
  obtain ⟨r, hr, _, hLog⟩ := G_radius G hGc
  let A : ℝ := 4 * ((2 * h + 1 : ℕ) : ℝ) * (h : ℝ) + 6 * (h : ℝ)^2
  let C := A * Real.sqrt N
  have hC : 0 ≤ C := by dsimp only [C, A]; positivity
  refine ⟨r / (C + 1), div_pos hr (by positivity), ?_⟩
  intro n _ V hV y i ε₁ hε₁ hε hP
  let β := Real.sqrt N * ε₁
  have hβ : 0 ≤ β := mul_nonneg (Real.sqrt_nonneg _) hε₁
  have hOp : PlaqBound V (RetainedAxialSmallness.twoBlocks y h i) β := fun μ ν z _ hz =>
    (opNorm_le_sqrt_mul_hs _).trans
      (mul_le_mul_of_nonneg_left (hP μ ν z hz) (Real.sqrt_nonneg _))
  have hBudget : C * ε₁ ≤ r := calc
    _ ≤ (C + 1) * ε₁ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε₁
    _ = ε₁ * (C + 1) := mul_comm _ _
    _ ≤ r := (le_div_iff₀ (by positivity : 0 < C + 1)).mp hε
  refine avgM_mem_of_log_radius G hGc (fun _ hW hw => (hLog hW hw).1) V hV y i h ?_
  intro p Γ Γ'
  have h0 := AxialReference.inBox_M (μ := i) (AxialReference.inM_zero h)
  have hm := AxialReference.inBox_M (μ := i) (offP_inM h p)
  have hmL := AxialReference.inBox_P (AxialReference.inP_shift (μ := i) (offP_inM h p))
  have hL := AxialReference.inBox_P (AxialReference.inP_shift (μ := i) (AxialReference.inM_zero h))
  rw [add_zero] at hL
  have hBound := loop_bound hV.gauge hβ hOp i (2 * h + 1) (offP h p)
    (AxialReference.natAbs_le (offP_inM h p)) h0 hm hL hmL
    (ordG h p Γ) (ordG h p Γ') (ordG_perm h p Γ) (ordG_perm h p Γ')
  rw [← AverageHolo.loop_eq_hol, Average.loop]
  exact hBound.trans (by simpa only [A, C, β, mul_assoc] using hBudget)

private theorem dataExtension_trans_of_trivial_paths {N n : ℕ} [NeZero n]
    (V : Config N n) (y : Site n) (h : ℕ) (p : Pts h)
    (hHol : ∀ Γ : Ords (offP h p), holG V y h p Γ = 1) :
    trans V y h p = 1 := by
  have hE : expsG V y h p = 0 := by
    funext i
    simp [expsG, hHol, LogM_one]
  rw [RelativeAverage.trans, hE, hHol, MeanTransports.mean,
    meanV_zero' (card_ords_pos (offP h p))]
  simp

/-- The two-block axial estimate with the seam fixed by the actual mean
average. This also bounds the positive bond crossing between the blocks. -/
theorem dataExtension_two_block_bond_bound {N n : ℕ} [NeZero N] [NeZero n]
    {G : GaugeGroup N} (V : Config N n) (hV : LatticeKappa.IsGField G V)
    (y : Site n) (h : ℕ) (i : Fin 4) {cax ε₁ : ℝ}
    (hOne : RetainedAxialSmallness.MeanAxialSmallnessAt G h cax) (hn : 4 * h + 4 ≤ n)
    (hε : 0 ≤ ε₁) (hSmall : (((2 * h + 1 : ℕ) : ℝ)^2 * ε₁) ≤ cax)
    (hP : PlaqBoundHS V (RetainedAxialSmallness.twoBlocks y h i) ε₁)
    (hLeft : ∀ p : Pts h, trans V y h p = 1)
    (hRight : ∀ p : Pts h, trans V (RetainedAxialSmallness.nextCentre y h i) h p = 1)
    (hAvg : avgM V y i h ∈ G.carrier) :
    let W := AxialReference.V0 y h i (avgM V y i h)
    ∀ b : Bond n, b.site ∈ RetainedAxialSmallness.twoBlocks y h i →
      b.plus ∈ RetainedAxialSmallness.twoBlocks y h i →
      ‖((V.val b * (W.val b)⁻¹ : GLN[N]) : Mat[N]) - 1‖ ≤
        59 * Real.sqrt N * (((2 * h + 1 : ℕ) : ℝ)^2 * ε₁) := by
  intro W b hb hb'
  let L : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  let α := L^2 * ε₁
  have hL : 0 < L := by dsimp only [L]; positivity
  have hα : 0 ≤ α := mul_nonneg (sq_nonneg L) hε
  have hEq : α / L^2 = ε₁ := mul_div_cancel_left₀ _ (pow_ne_zero _ hL.ne')
  have hn₂ : 4 * h + 2 ≤ n := by omega
  have hW : LatticeKappa.IsGField G W := AxialReference.V0_mem hAvg
  have hP₀ : PlaqBoundHS V (RetainedAxialSmallness.twoBlocks y h i) (α / L^2) := by
    rw [hEq]
    exact hP
  have hFlat : PlaqBoundHS W (RetainedAxialSmallness.twoBlocks y h i) (α / L^2) := by
    rw [hEq]
    intro μ ν z hz
    by_cases hμν : μ = ν
    · subst ν
      rw [plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      exact hε
    have hOp := AxialReference.plaqBound_V0 (N := N) (y := y) (μ := i) (W := avgM V y i h)
      hn₂ (β := ε₁) hε
    exact (hs_le_opNorm (NeZero.pos N) _).trans (hOp μ ν z hμν hz)
  have hLNorm (p : Pts h) : trans W y h p = 1 := by
    apply dataExtension_trans_of_trivial_paths
    intro Γ
    exact AxialReference.hol_stair_minus hn₂ (offP_inM h p)
      ((ordG_perm h p Γ).nodup_iff.mpr (by decide))
  have hRNorm (p : Pts h) : trans W (RetainedAxialSmallness.nextCentre y h i) h p = 1 := by
    apply dataExtension_trans_of_trivial_paths
    intro Γ
    exact AxialReference.hol_stair_plus hn₂ (offP_inM h p)
      ((ordG_perm h p Γ).nodup_iff.mpr (by decide))
  have hAvgEq : avgM W y i h = avgM V y i h := dataExtension_avgM_reference G y h i _ hn₂
  have hZero : ‖((avgM V y i h * (avgM W y i h)⁻¹ : GLN[N]) : Mat[N]) - 1‖ ≤ 0 := by
    rw [hAvgEq, mul_inv_cancel, Units.val_one, sub_self, norm_zero]
  have hSmall₀ : α + 0 ≤ cax := by simpa only [add_zero] using hSmall
  have hBound := hOne W V y i α 0 hn hW hV hα hSmall₀ hFlat hP₀
    (fun p => (hLeft p).trans (hLNorm p).symm)
    (fun p => (hRight p).trans (hRNorm p).symm) hZero b hb hb'
  simpa only [add_zero] using hBound

private theorem dataExtension_parent_left (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (y : Level[S, j + 1]) (w : Level[S, j])
    (hw : AxialReference.Bm (up (hS S) S.mT S.k j y) (hS S) w) :
    parent S j w = y := by
  rw [← StraightExtension.ofs_rep (up (hS S) S.mT S.k j y) (hS S) w]
  exact parent_of_child S hj y _ hw

private theorem dataExtension_parent_right (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (y : Level[S, j + 1]) (i : Fin 4) (w : Level[S, j])
    (hw : AxialReference.Bp (up (hS S) S.mT S.k j y) (hS S) i w) :
    parent S j w = y + unit _ i := by
  have hn := RetainedInteriorAveragesStep.level_size S hj
  have hB := bp_is_next_bm S hj (by omega : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j) y i w hw
  exact dataExtension_parent_left S hj (y + unit _ i) w hB

/-- On a pair of neighbouring blocks the one-step straight extension
agrees with the two-block reference for that particular coarse bond. -/
theorem dataExtension_straight_on_pair {N : ℕ} (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (Z : Config N (nn (hS S) S.mT S.k (j + 1))) (y : Level[S, j + 1]) (i : Fin 4)
    (ν : Fin 4) (x : Level[S, j]) :
    let z := up (hS S) S.mT S.k j y
    let h := hS S
    (AxialReference.Bm z h x ∨ AxialReference.Bp z h i x) →
    (AxialReference.Bm z h (x + unit _ ν) ∨ AxialReference.Bp z h i (x + unit _ ν)) →
    RetainedChainTransport.straightExtension h S.mT S.k (j + 1) Z j ν x =
      AxialReference.V0 z h i (Z i y) ν x := by
  intro z h hx hx'
  have hn := RetainedInteriorAveragesStep.level_size S hj
  have hLeft := dataExtension_parent_left S hj y
  have hRight := dataExtension_parent_right S hj y i
  have hRep := StraightExtension.rep_succ hn hx ν
  have hLow (w : Level[S, j]) (hw : AxialReference.Bm z h w) : AxialReference.rep z h w i ≤ h :=
    (hw i).2
  have hHigh (w : Level[S, j]) (hw : AxialReference.Bp z h i w) :
      (h : ℤ) + 1 ≤ AxialReference.rep z h w i := ((hw i).2 rfl).1
  have hRepCoord : AxialReference.rep z h (x + unit _ ν) i =
      AxialReference.rep z h x i + (Pi.single ν (1 : ℤ) : Fin 4 → ℤ) i := by
    rw [hRep]
    rfl
  have href (hs : (AxialReference.Bm z h x ∧ AxialReference.Bm z h (x + unit _ ν)) ∨
      (AxialReference.Bp z h i x ∧ AxialReference.Bp z h i (x + unit _ ν))) :
      AxialReference.V0 z h i (Z i y) ν x = 1 :=
    AxialReference.val_inside ⟨x, ν, true⟩ hs
  unfold RetainedChainTransport.straightExtension
  rw [dataExtension_coarseCentre, dataExtension_coarseCentre]
  rcases hx with hl | hr <;> rcases hx' with hl' | hr'
  · rw [hLeft x hl, hLeft _ hl', ite_eq_left rfl, href (Or.inl ⟨hl, hl'⟩)]
  · have hDir : ν = i := by
      by_contra hNe
      have h₁ := hLow x hl
      have h₂ := hHigh (x + unit _ ν) hr'
      rw [hRepCoord, Pi.single_eq_of_ne (Ne.symm hNe), add_zero] at h₂
      omega
    subst ν
    have hSize : 1 < nn (hS S) S.mT S.k (j + 1) := by
      unfold nn
      exact (by decide : 1 < 2).trans_le (Nat.le_mul_of_pos_right _
        (pow_pos (by omega : 0 < 2 * hS S + 1) _))
    rw [hLeft x hl, hRight _ hr', ite_eq_right (Ne.symm (add_unit_ne hSize y i))]
    simp only [AxialReference.V0, hl, hr', and_self, ite_true]
  · have h₁ := hHigh x hr
    have h₂ := hLow (x + unit _ ν) hl'
    have hNonneg : 0 ≤ (Pi.single ν (1 : ℤ) : Fin 4 → ℤ) i := by
      by_cases hi : i = ν <;> simp [Pi.single_apply, hi]
    rw [hRepCoord] at h₂
    omega
  · rw [hRight x hr, hRight _ hr', ite_eq_left rfl, href (Or.inr ⟨hr, hr'⟩)]

/-- Averaging the actual one-step straight extension reads the original
coarse bond exactly. -/
theorem dataExtension_Mcfg_straight {N : ℕ} (G : GaugeGroup N) (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (Z : Config N (nn (hS S) S.mT S.k (j + 1))) (y : Level[S, j + 1]) (i : Fin 4) :
    Mcfg (hS S) S.mT S.k (fun _ => True) (fun W : GLN[N] => LogM (W : Mat[N])) j
      (RetainedChainTransport.straightExtension (hS S) S.mT S.k (j + 1) Z j) i y = Z i y := by
  let z := up (hS S) S.mT S.k j y
  have hn := RetainedInteriorAveragesStep.level_size S hj
  have hn₂ : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j := by omega
  rw [Mcfg_LogM]
  change avgM (RetainedChainTransport.straightExtension (hS S) S.mT S.k (j + 1) Z j)
    z i (hS S) = Z i y
  refine (avgM_local hn₂ (fun ν x hx hx' => dataExtension_straight_on_pair S hj Z y i ν x hx hx')).trans ?_
  exact dataExtension_avgM_reference G z (hS S) i (Z i y) hn₂

/-- Bondwise control against the straight reference gives a uniform
one-step estimate for the actual logarithmic average. -/
theorem dataExtension_avgM_reference_stability {N n : ℕ} [NeZero n] (G : GaugeGroup N)
    (U : Config N n) (hU : LatticeKappa.IsGField G U) (y : Site n) (h : ℕ) (i : Fin 4)
    (Z : GLN[N]) (hZ : Z ∈ G.carrier) (hn : 4 * h + 2 ≤ n) {d : ℝ} (hd : 0 ≤ d)
    (hSmall : 6 * ((2 * h + 1 : ℕ) : ℝ) * d ≤ 1 / 2) :
    let W := AxialReference.V0 y h i Z
    (∀ b : Bond n, (AxialReference.Bm y h b.site ∨ AxialReference.Bp y h i b.site) →
      (AxialReference.Bm y h b.plus ∨ AxialReference.Bp y h i b.plus) →
        ‖((U.val b * (W.val b)⁻¹ : GLN[N]) : Mat[N]) - 1‖ ≤ d) →
    ‖((avgM U y i h * Z⁻¹ : GLN[N]) : Mat[N]) - 1‖ ≤ 25 * ((2 * h + 1 : ℕ) : ℝ) * d := by
  intro W hDiff
  let L := 2 * h + 1
  let η := 6 * (L : ℝ) * d
  have hW : LatticeKappa.IsGField G W := AxialReference.V0_mem hZ
  have hSegment (b : Bond n) (hb : b ∈ segZ i y (L : ℤ)) :
      ‖((U.val b * (W.val b)⁻¹ : GLN[N]) : Mat[N]) - 1‖ ≤ d := by
    have hPath := (StraightExtension.paths_in (y := y) hn i (AxialReference.inM_zero h)
      [] List.nodup_nil).2.2
    have hb' : b ∈ segZ i (ofs y 0) (L : ℤ) := by rwa [ofs_zero]
    have hEnds := hPath b hb'
    exact hDiff b hEnds.1 hEnds.2
  have hSeg := LatticeKappa.hol_ratio hU.gauge hW.gauge (segZ i y (L : ℤ)) hSegment
  have hReference : W.hol (segZ i y (L : ℤ)) = Z := AxialReference.hol_ctilde hn
  rw [hReference, length_segZ, Int.natAbs_natCast] at hSeg
  have hNodup (p : Pts h) (Γ : Ords (offP h p)) : (ordG h p Γ).Nodup :=
    (ordG_perm h p Γ).nodup_iff.mpr (by decide)
  have hFlat := (AxialReference.avg_V0 (y := y) (μ := i) (W := Z) hn G (offP h)
    (offP_inM h) (ordG h) (ordG h) hNodup hNodup).1
  have hLoop (p : Pts h) (Γ Γ' : Ords (offP h p)) :
      ‖(U.hol (AverageHolo.lpath y i L (offP h) (ordG h) p Γ Γ') : Mat[N]) - 1‖ ≤ η := by
    let γ := AverageHolo.lpath y i L (offP h) (ordG h) p Γ Γ'
    have hFlatLoop : W.hol γ = 1 := by
      dsimp only [γ, L]
      rw [← AverageHolo.loop_eq_hol]
      exact hFlat p Γ Γ'
    have hΓ γb (hb : γb ∈ γ) : ‖((U.val γb * (W.val γb)⁻¹ : GLN[N]) : Mat[N]) - 1‖ ≤ d := by
      have he := averaging_loop_bonds hn y i p Γ Γ' hb
      exact hDiff γb he.1 he.2
    have hClose := LatticeKappa.hol_ratio hU.gauge hW.gauge γ hΓ
    rw [hFlatLoop, _root_.inv_one, mul_one] at hClose
    have hLength : γ.length ≤ 6 * L := by
      have hFirst := BlockHolonomies.length_stair_le y (offP_inM h p) (ordG_perm h p Γ)
      have hSecond := BlockHolonomies.length_stair_le (ofs y (Pi.single i (L : ℤ)))
        (offP_inM h p) (ordG_perm h p Γ')
      simp only [γ, AverageHolo.lpath, List.length_append, RegularAverages.length_rv,
        length_segZ, Int.natAbs_natCast]
      dsimp only [L] at *
      omega
    exact hClose.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hLength) hd)
  have hβ : ‖AverageHolo.betaLog U y i L (offP h) (ordG h)‖ ≤ 2 * η := by
    unfold AverageHolo.betaLog
    refine RegularAverages.norm_wsum_le (by rw [card_pts]; positivity)
      (fun p => card_ords_pos (offP h p)) _ fun p Γ Γ' => ?_
    rw [norm_smul, norm_div, norm_one, Complex.norm_I, div_one, one_mul]
    have hLog := RegularAverages.norm_LogM_le ((hLoop p Γ Γ').trans hSmall)
    exact hLog.trans (mul_le_mul_of_nonneg_left (hLoop p Γ Γ') (by norm_num))
  let E := expU (Complex.I • AverageHolo.betaLog U y i L (offP h) (ordG h))
  let B : GLN[N] := U.hol (segZ i y (L : ℤ)) * Z⁻¹
  have hExp : ‖(E : Mat[N]) - 1‖ ≤ 2 * (2 * η) := by
    dsimp only [E]
    rw [expU_val]
    have h := BakerCampbellHausdorff.norm_exp_sub_one_le ℂ
      (Complex.I • AverageHolo.betaLog U y i L (offP h) (ordG h))
    rw [norm_smul, Complex.norm_I, one_mul] at h
    exact h.trans (exp_sub_one_le_two_mul (norm_nonneg _) hβ (by linarith only [hSmall]))
  have hZU : IsU Z := G.unitary _ hZ
  have hUB : IsU B := (hol_isU hU.gauge _).mul hZU.inv
  have hSplit : ((E * B : GLN[N]) : Mat[N]) - 1 = ((E : Mat[N]) - 1) * (B : Mat[N]) + ((B : Mat[N]) - 1) := by
    rw [Units.val_mul]
    noncomm_ring
  change ‖((E * U.hol (segZ i y (L : ℤ)) * Z⁻¹ : GLN[N]) : Mat[N]) - 1‖ ≤ _
  rw [mul_assoc, show U.hol (segZ i y (L : ℤ)) * Z⁻¹ = B from rfl, hSplit]
  refine (norm_add_le _ _).trans ?_
  rw [CStarRing.norm_mul_mem_unitary _ hUB]
  exact (add_le_add hExp hSeg).trans_eq (by dsimp only [η]; ring)

/-- A lower-layer bond meeting the removed domain reads the straight
extension of the upper data. -/
theorem dataExtension_layerConfig_new {N : ℕ} (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (V : LBond (S.truncate (j + 1)) → GLN[N]) (u : Site (SequenceAverages.N0 S) → GLN[N])
    (i : Fin 4) (x : Level[S, j])
    (hIn : levelPoint S j x ∈ S.Ω (j + 1) ∨ levelPoint S j (x + unit _ i) ∈ S.Ω (j + 1)) :
    layerConfig (S.truncate j) (dataExtensionLowerData S j V u) j i x =
      RetainedChainTransport.straightExtension (hS S) S.mT S.k (j + 1)
        (layerConfig (S.truncate (j + 1)) V (j + 1)) j i x := by
  let low := S.truncate j
  let high := S.truncate (j + 1)
  let q := (j, levelPoint S j x, i)
  have hStep := RetainedInteriorStraddling.levelPoint_step S hj.le x i
  have hL : SequenceIndex.IsLayerBond low q := by
    refine (dataExtension_bond_at_truncation S j hj.le _ i).mpr ⟨levelPoint_mem_lattice S hj.le x, ?_⟩
    rw [← hStep]
    exact hIn.imp (fun hz => S.Ω_succ j hz) (fun hz => S.Ω_succ j hz)
  have hNo : ¬ SequenceIndex.IsLayerBond high q := by
    intro h
    have hold := (dataExtension_bond_below_truncation S (j + 1) q (Nat.lt_succ_self j)).mp h
    have hEnds : levelPoint S j x ∉ S.Ω (j + 1) ∧
        levelPoint S j (x + unit _ i) ∉ S.Ω (j + 1) := ⟨hold.2.2.2.1, hStep.symm ▸ hold.2.2.2.2⟩
    exact hIn.elim hEnds.1 hEnds.2
  classical
  change (if hq : SequenceIndex.IsLayerBond low q then dataExtensionLowerData S j V u ⟨q, hq⟩ else 1) = _
  rw [dite_eq_left hL]
  unfold dataExtensionLowerData
  dsimp only
  split
  · rename_i h
    exact (hNo h).elim
  · have hx := RetainedInteriorStraddling.levelCoordinates S hj.le x
    rw [hx]

/-- A lower-layer bond with both endpoints outside the removed domain
reads the original data in the explicit mean-transport gauge. -/
theorem dataExtension_layerConfig_outer {N : ℕ} [NeZero N] (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (V : LBond (S.truncate (j + 1)) → GLN[N]) (i : Fin 4) (x : Level[S, j])
    (hIn : levelPoint S j x ∈ S.Ω j ∨ levelPoint S j (x + unit _ i) ∈ S.Ω j)
    (hOut : levelPoint S j x ∉ S.Ω (j + 1)) (hOut' : levelPoint S j (x + unit _ i) ∉ S.Ω (j + 1)) :
    let u := dataExtensionGauge S j V
    layerConfig (S.truncate j) (dataExtensionLowerData S j V u) j i x =
      ((layerConfig (S.truncate (j + 1)) V j).gauge (dataExtensionLevelGauge S j V)) i x := by
  intro u
  let high := S.truncate (j + 1)
  let q := (j, levelPoint S j x, i)
  rw [dataExtension_layerConfig_agrees S le_rfl hj V u i x (Or.inr ⟨hOut, hOut'⟩)]
  have hStep := RetainedInteriorStraddling.levelPoint_step S hj.le x i
  have hOld : SequenceIndex.IsLayerBond high q := by
    refine (dataExtension_bond_below_truncation S (j + 1) q (Nat.lt_succ_self j)).mpr ?_
    exact ⟨hj.le, levelPoint_mem_lattice S hj.le x, hStep ▸ hIn, hOut, hStep ▸ hOut'⟩
  rw [layerConfig_gauge_at_bond high V u i x hOld]
  have hLift (z : Level[S, j]) :
      u (SFCov.ups (hS S) S.mT S.k j z) = dataExtensionLevelGauge S j V z := by
    rw [fineAtLevel S hj.le z]
    exact dataExtensionGauge_at_level S hj.le V z
  change u (SFCov.ups (hS S) S.mT S.k j x) * layerConfig high V j i x *
      (u (SFCov.ups (hS S) S.mT S.k j (x + unit (nn (hS S) S.mT S.k j) i)))⁻¹ =
    dataExtensionLevelGauge S j V x * layerConfig high V j i x *
      (dataExtensionLevelGauge S j V (x + unit (nn (hS S) S.mT S.k j) i))⁻¹
  rw [hLift x, hLift (x + unit (nn (hS S) S.mT S.k j) i)]

private theorem dataExtension_inverse_ratio {N : ℕ} {A B : GLN[N]}
    (hA : IsU A) (hB : IsU B) :
    ‖((A⁻¹ * B : GLN[N]) : Mat[N]) - 1‖ =
      ‖((A * B⁻¹ : GLN[N]) : Mat[N]) - 1‖ := by
  have hEq : A⁻¹ * B = A⁻¹ * (A * B⁻¹)⁻¹ * (A⁻¹)⁻¹ := by group
  rw [hEq, norm_conj_sub_one' hA.inv, norm_inv_sub_one' (hA.mul hB.inv)]

/-- A local ratio bound on positive bonds controls the corresponding
oriented bonds with the same constant. -/
theorem dataExtension_oriented_ratio {N n : ℕ} [NeZero n] (U W : Config N n)
    (hU : U.IsGaugeField) (hW : W.IsGaugeField) (D : Set (Site n)) {d : ℝ}
    (h : ∀ i x, x ∈ D → x + unit _ i ∈ D → ‖((U i x * (W i x)⁻¹ : GLN[N]) : Mat[N]) - 1‖ ≤ d)
    (b : Bond n) (hb : b.site ∈ D) (hb' : b.plus ∈ D) :
    ‖((U.val b * (W.val b)⁻¹ : GLN[N]) : Mat[N]) - 1‖ ≤ d := by
  rcases b with ⟨x, i, e⟩
  cases e
  · change x - unit _ i ∈ D at hb'
    have hEnd : x - unit _ i + unit _ i ∈ D := by rw [sub_add_cancel]; exact hb
    change ‖(((U i (x - unit _ i))⁻¹ * ((W i (x - unit _ i))⁻¹)⁻¹ : GLN[N]) : Mat[N]) - 1‖ ≤ d
    rw [_root_.inv_inv, dataExtension_inverse_ratio (hU i _) (hW i _)]
    exact h i _ hb' hEnd
  · exact h i x hb hb'

private theorem dataExtension_active_pair_centres (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (y : Level[S, j + 1]) (i : Fin 4)
    (hIn : levelPoint S (j + 1) y ∈ S.Ω (j + 1) ∨
      levelPoint S (j + 1) (y + unit _ i) ∈ S.Ω (j + 1)) :
    (levelPoint S (j + 1) y ∉ S.Ω (j + 1) → dataExtensionSelected S j y) ∧
      (levelPoint S (j + 1) (y + unit _ i) ∉ S.Ω (j + 1) →
        dataExtensionSelected S j (y + unit _ i)) := by
  let Y := levelPoint S (j + 1) y
  let Y' := levelPoint S (j + 1) (y + unit _ i)
  have hDist : dist Y Y' ≤ sp S.L S.k (j + 1) := by
    have he : Y' = S.bend (j + 1) Y i := by
      exact (RetainedInteriorStraddling.levelPoint_step S hj.succ_le y i).trans
        (SFBounds.bend_eq_step S (j + 1) Y i).symm
    rw [he]
    exact S.dist_bend (j + 1) Y i
  have hRadius : 0 ≤ sp S.L S.k (j + 1) := (Lattices.sp_pos S.Lpos _).le
  exact ⟨fun h => ⟨h, ⟨Y', hIn.resolve_left h, hDist.trans (by linarith only [hRadius])⟩⟩,
    fun h => ⟨h, ⟨Y, hIn.resolve_right h, (by rwa [dist_comm] :
      dist Y' Y ≤ sp S.L S.k (j + 1)) |>.trans (by linarith only [hRadius])⟩⟩⟩

/-- Both averaging blocks of a last-layer bond lie in the preceding
domain. Child sites outside the last domain belong to selected blocks. -/
theorem dataExtension_active_pair_sites (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) (y : Level[S, j + 1]) (i : Fin 4)
    (hIn : levelPoint S (j + 1) y ∈ S.Ω (j + 1) ∨
      levelPoint S (j + 1) (y + unit _ i) ∈ S.Ω (j + 1))
    {x : Level[S, j]}
    (hx : AxialReference.Bm (up (hS S) S.mT S.k j y) (hS S) x ∨
      AxialReference.Bp (up (hS S) S.mT S.k j y) (hS S) i x) :
    levelPoint S j x ∈ S.Ω j ∧
      (levelPoint S j x ∉ S.Ω (j + 1) → dataExtensionSelected S j (parent S j x)) := by
  have hCentres := dataExtension_active_pair_centres S hj y i hIn
  have hParent : parent S j x = y ∨ parent S j x = y + unit _ i :=
    hx.imp (dataExtension_parent_left S hj y x) (dataExtension_parent_right S hj y i x)
  have hOut (h : levelPoint S j x ∉ S.Ω (j + 1)) : dataExtensionSelected S j (parent S j x) := by
    have he : levelPoint S (j + 1) (parent S j x) ∉ S.Ω (j + 1) :=
      fun hz => h ((parent_mem_Ω_iff S hj x).mp hz)
    rcases hParent with hp | hp
    · rw [hp] at he ⊢
      exact hCentres.1 he
    · rw [hp] at he ⊢
      exact hCentres.2 he
  refine ⟨?_, hOut⟩
  by_cases hz : levelPoint S j x ∈ S.Ω (j + 1)
  · exact S.Ω_succ j hz
  have hSel := hOut hz
  have hMem : levelPoint S j x ∈ S.Δy (j + 1, levelPoint S (j + 1) (parent S j x)) :=
    S.mem_Δy.mpr ⟨parent_cell S hj x, T_zero_of_mem S (levelPoint_mem_lattice S hj.le x)⟩
  exact (dataExtension_outerBlock S hj hRM (levelPoint_mem_lattice S hj.succ_le _) hSel.1 hSel.2 hMem).1

private theorem dataExtension_same_exterior_parent (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (y : Level[S, j + 1]) (i ν : Fin 4) (x : Level[S, j])
    (hIn : levelPoint S (j + 1) y ∈ S.Ω (j + 1) ∨
      levelPoint S (j + 1) (y + unit _ i) ∈ S.Ω (j + 1)) :
    let z := up (hS S) S.mT S.k j y
    (AxialReference.Bm z (hS S) x ∨ AxialReference.Bp z (hS S) i x) →
    (AxialReference.Bm z (hS S) (x + unit _ ν) ∨ AxialReference.Bp z (hS S) i (x + unit _ ν)) →
    levelPoint S j x ∉ S.Ω (j + 1) → levelPoint S j (x + unit _ ν) ∉ S.Ω (j + 1) →
    parent S j (x + unit _ ν) = parent S j x := by
  intro z hx hx' hOut hOut'
  have hResolve (w : Level[S, j]) (hw : AxialReference.Bm z (hS S) w ∨
      AxialReference.Bp z (hS S) i w) :
      parent S j w = y ∨ parent S j w = y + unit _ i :=
    hw.imp (dataExtension_parent_left S hj y w) (dataExtension_parent_right S hj y i w)
  have hP := hResolve x hx
  have hP' := hResolve (x + unit _ ν) hx'
  have hNot (w : Level[S, j]) (hw : levelPoint S j w ∉ S.Ω (j + 1)) :
      levelPoint S (j + 1) (parent S j w) ∉ S.Ω (j + 1) :=
    fun h => hw ((parent_mem_Ω_iff S hj w).mp h)
  rcases hIn with hIn | hIn
  · have hNe (w : Level[S, j]) (hw : levelPoint S j w ∉ S.Ω (j + 1)) :
        parent S j w ≠ y := fun hp => hNot w hw (hp.symm ▸ hIn)
    exact (hP'.resolve_left (hNe _ hOut')).trans (hP.resolve_left (hNe _ hOut)).symm
  · have hNe (w : Level[S, j]) (hw : levelPoint S j w ∉ S.Ω (j + 1)) :
        parent S j w ≠ y + unit _ i := fun hp => hNot w hw (hp.symm ▸ hIn)
    exact (hP'.resolve_right (hNe _ hOut')).trans (hP.resolve_right (hNe _ hOut)).symm

/-- On the blocks of a coarse bond meeting the removed domain, the extended
field differs from the straight reference only on normalised outer bonds. -/
theorem dataExtension_active_pair_bond_bound {N : ℕ} [NeZero N] {G : GaugeGroup N}
    (S : SeqDom) {j : ℕ} (hj : j < S.k) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (V : LBond (S.truncate (j + 1)) → GLN[N]) (hV : ∀ c, V c ∈ G.carrier)
    {cax ε₁ : ℝ} (hε : 0 ≤ ε₁)
    (hOne : RetainedAxialSmallness.AxialOneBlockSmallnessAt G (hS S) .mean cax)
    (hSmall : (S.L : ℝ)^2 * ε₁ ≤ cax)
    (hP : ∀ i k x, IsDataPlaquette (S.truncate (j + 1)) j i k x →
      (∃ a b, levelPoint S j (dataCorner S j i k x a b) ∈ dataExtensionBoundary S (j + 1)) →
      hs ((plaq (dataAtLevel (S.truncate (j + 1)) V j) i k x : Mat[N]) - 1) ≤ ε₁)
    (hu : ∀ x, dataExtensionGauge S j V x ∈ G.carrier)
    (hAxis : ∀ y : Level[S, j + 1], dataExtensionSelected S j y →
      ∀ p : Pts (hS S), trans ((layerConfig (S.truncate (j + 1)) V j).gauge
        (dataExtensionLevelGauge S j V)) (up (hS S) S.mT S.k j y) (hS S) p = 1)
    (y : Level[S, j + 1]) (i : Fin 4)
    (hIn : levelPoint S (j + 1) y ∈ S.Ω (j + 1) ∨
      levelPoint S (j + 1) (y + unit _ i) ∈ S.Ω (j + 1)) (ν : Fin 4) (x : Level[S, j]) :
    let z := up (hS S) S.mT S.k j y
    let Z := layerConfig (S.truncate (j + 1)) V (j + 1)
    let W := layerConfig (S.truncate j) (dataExtensionLowerData S j V (dataExtensionGauge S j V)) j
    (AxialReference.Bm z (hS S) x ∨ AxialReference.Bp z (hS S) i x) →
    (AxialReference.Bm z (hS S) (x + unit _ ν) ∨ AxialReference.Bp z (hS S) i (x + unit _ ν)) →
    ‖((W ν x * (AxialReference.V0 z (hS S) i (Z i y) ν x)⁻¹ : GLN[N]) : Mat[N]) - 1‖ ≤
      59 * Real.sqrt N * ((S.L : ℝ)^2 * ε₁) := by
  intro z Z W hx hx'
  let F := RetainedChainTransport.straightExtension (hS S) S.mT S.k (j + 1) Z j
  have hReference : F ν x = AxialReference.V0 z (hS S) i (Z i y) ν x :=
    dataExtension_straight_on_pair S hj Z y i ν x hx hx'
  have hxSite := dataExtension_active_pair_sites S hj hRM y i hIn hx
  have hx'Site := dataExtension_active_pair_sites S hj hRM y i hIn hx'
  by_cases hNew : levelPoint S j x ∈ S.Ω (j + 1) ∨ levelPoint S j (x + unit _ ν) ∈ S.Ω (j + 1)
  · have hField : W ν x = F ν x := dataExtension_layerConfig_new S hj V _ ν x hNew
    rw [← hReference, hField, mul_inv_cancel, Units.val_one, sub_self, norm_zero]
    positivity
  have hOut := (not_or.mp hNew).1
  have hOut' := (not_or.mp hNew).2
  have hParent := dataExtension_same_exterior_parent S hj y i ν x hIn hx hx' hOut hOut'
  have hRef : F ν x = 1 := by
    change RetainedChainTransport.straightExtension (hS S) S.mT S.k (j + 1) Z j ν x = 1
    unfold RetainedChainTransport.straightExtension
    rw [dataExtension_coarseCentre, dataExtension_coarseCentre, hParent, ite_eq_left rfl]
  rw [← hReference, hRef, _root_.inv_one, mul_one]
  let U : Config N (nn (hS S) S.mT S.k j) := layerConfig (S.truncate (j + 1)) V j
  let v : Level[S, j] → GLN[N] := dataExtensionLevelGauge S j V
  have hOld : W ν x = (U.gauge v) ν x :=
    dataExtension_layerConfig_outer S hj V ν x (Or.inl hxSite.1) hOut hOut'
  rw [hOld]
  have hv (w : Level[S, j]) : v w ∈ G.carrier := by
    have he := hu (crd S 0 (levelPoint S j w))
    rw [dataExtensionGauge_at_level S hj.le V w] at he
    exact he
  have hU : LatticeKappa.IsGField G (U.gauge v) := by
    intro i w
    exact G.carrier.mul_mem
      (G.carrier.mul_mem (hv w) (dataExtension_layerConfig_mem G (S.truncate (j + 1)) V hV j i w))
      (G.carrier.inv_mem (hv (w + unit _ i)))
  let p := parent S j x
  have hp := hxSite.2 hOut
  have hP₁ := dataExtension_outerBlock_plaquettes S hj hRM p hp.1 hp.2 V ε₁ hε hP
  have hP₂ : PlaqBoundHS (U.gauge v)
      (RetainedCloseTransports.block (up (hS S) S.mT S.k j p) (hS S)) ε₁ := by
    intro μ κ w hw
    rw [plaq_gauge]
    change hs (Ad (v w) (plaq U μ κ w : Mat[N]) - 1) ≤ ε₁
    rw [Ad_sub_one, GaugeGroup.hs_Ad (hv w)]
    exact hP₁ μ κ w hw
  exact dataExtension_one_block_bond_bound S hj (U.gauge v) hU hε hOne hSmall ν x
    hParent hP₂ (hAxis p hp)

/-- The extension controls the actual logarithmic average on a coarse bond
of the last layer. -/
theorem dataExtension_active_pair_average_bound {N : ℕ} [NeZero N] {G : GaugeGroup N}
    (S : SeqDom) {j : ℕ} (hj : j < S.k) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (V : LBond (S.truncate (j + 1)) → GLN[N]) (hV : ∀ c, V c ∈ G.carrier)
    {cax ε₁ : ℝ} (hε : 0 ≤ ε₁)
    (hOne : RetainedAxialSmallness.AxialOneBlockSmallnessAt G (hS S) .mean cax)
    (hSmall : (S.L : ℝ)^2 * ε₁ ≤ cax)
    (hP : ∀ i k x, IsDataPlaquette (S.truncate (j + 1)) j i k x →
      (∃ a b, levelPoint S j (dataCorner S j i k x a b) ∈ dataExtensionBoundary S (j + 1)) →
      hs ((plaq (dataAtLevel (S.truncate (j + 1)) V j) i k x : Mat[N]) - 1) ≤ ε₁)
    (hu : ∀ x, dataExtensionGauge S j V x ∈ G.carrier)
    (hAxis : ∀ y : Level[S, j + 1], dataExtensionSelected S j y →
      ∀ p : Pts (hS S), trans ((layerConfig (S.truncate (j + 1)) V j).gauge
        (dataExtensionLevelGauge S j V)) (up (hS S) S.mT S.k j y) (hS S) p = 1)
    (y : Level[S, j + 1]) (i : Fin 4)
    (hIn : levelPoint S (j + 1) y ∈ S.Ω (j + 1) ∨
      levelPoint S (j + 1) (y + unit _ i) ∈ S.Ω (j + 1))
    (hLoop : 6 * (S.L : ℝ) * (59 * Real.sqrt N * ((S.L : ℝ)^2 * ε₁)) ≤ 1 / 2) :
    let u := dataExtensionGauge S j V
    let W := layerConfig (S.truncate j) (dataExtensionLowerData S j V u) j
    let Z := layerConfig (S.truncate (j + 1)) V (j + 1)
    ‖((Mcfg (hS S) S.mT S.k (fun _ => True) (fun U : GLN[N] => LogM (U : Mat[N])) j W i y *
      (Z i y)⁻¹ : GLN[N]) : Mat[N]) - 1‖ ≤ 25 * (S.L : ℝ) * (59 * Real.sqrt N * ((S.L : ℝ)^2 * ε₁)) := by
  intro u W Z
  let W' : Config N (nn (hS S) S.mT S.k j) := W
  change ‖((Mcfg (hS S) S.mT S.k (fun _ => True) (fun U : GLN[N] => LogM (U : Mat[N])) j W' i y *
    (Z i y)⁻¹ : GLN[N]) : Mat[N]) - 1‖ ≤ _
  let z := up (hS S) S.mT S.k j y
  let R := AxialReference.V0 z (hS S) i (Z i y)
  let D : Set (Level[S, j]) := {w | AxialReference.Bm z (hS S) w ∨ AxialReference.Bp z (hS S) i w}
  let d := 59 * Real.sqrt N * ((S.L : ℝ)^2 * ε₁)
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hW : LatticeKappa.IsGField G W' := dataExtension_layerConfig_mem G (S.truncate j)
    (dataExtensionLowerData S j V u) (dataExtensionLowerData_mem G S j V hV u hu) j
  have hZ : Z i y ∈ G.carrier :=
    dataExtension_layerConfig_mem G (S.truncate (j + 1)) V hV (j + 1) i y
  have hR : LatticeKappa.IsGField G R := AxialReference.V0_mem hZ
  have hPos (ν : Fin 4) (x : Level[S, j]) (hx : x ∈ D) (hx' : x + unit _ ν ∈ D) :
      ‖((W' ν x * (R ν x)⁻¹ : GLN[N]) : Mat[N]) - 1‖ ≤ d :=
    dataExtension_active_pair_bond_bound S hj hRM V hV hε hOne hSmall hP hu hAxis y i hIn ν x hx hx'
  have hLocal (b : Bond (nn (hS S) S.mT S.k j)) (hb : b.site ∈ D) (hb' : b.plus ∈ D) :
      ‖((W'.val b * (R.val b)⁻¹ : GLN[N]) : Mat[N]) - 1‖ ≤ d :=
    dataExtension_oriented_ratio W' R hW.gauge hR.gauge D hPos b hb hb'
  have hn := RetainedInteriorAveragesStep.level_size S hj
  have hn₂ : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j := by omega
  have hLoop' : 6 * ((2 * hS S + 1 : ℕ) : ℝ) * d ≤ 1 / 2 := by rwa [← L_eq S]
  have h := dataExtension_avgM_reference_stability G W' hW z (hS S) i (Z i y) hZ hn₂ hd hLoop' hLocal
  rw [← L_eq S] at h
  rw [Mcfg_LogM]
  exact h

/-- The comparison field at the removed level reads the upper data on
its layer and the actual average of the gauged data on exterior bonds. -/
def dataExtensionComparisonData {N : ℕ} (S : SeqDom) (j : ℕ)
    (V : LBond (S.truncate (j + 1)) → GLN[N]) : Config N (nn (hS S) S.mT S.k (j + 1)) :=
  dataAtLevel (S.truncate (j + 1))
    (gaugeLayerData (S.truncate (j + 1)) V (dataExtensionGauge S j V)) (j + 1)

private theorem dataExtension_outer_pair_region (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) (y : Level[S, j + 1]) (i : Fin 4)
    (hy : dataExtensionSelected S j y) (hy' : dataExtensionSelected S j (y + unit _ i))
    {x : Level[S, j]} (hx : AxialReference.Bm (up (hS S) S.mT S.k j y) (hS S) x ∨
      AxialReference.Bp (up (hS S) S.mT S.k j y) (hS S) i x) :
    levelPoint S j x ∈ S.Ω j ∧ levelPoint S j x ∉ S.Ω (j + 1) ∧
      levelPoint S j x ∈ dataExtensionBoundary S (j + 1) := by
  have hParent := hx.imp (dataExtension_parent_left S hj y x) (dataExtension_parent_right S hj y i x)
  have hSel : dataExtensionSelected S j (parent S j x) :=
    hParent.elim (fun hp => hp.symm ▸ hy) (fun hp => hp.symm ▸ hy')
  have hMem : levelPoint S j x ∈ S.Δy (j + 1, levelPoint S (j + 1) (parent S j x)) :=
    S.mem_Δy.mpr ⟨parent_cell S hj x, T_zero_of_mem S (levelPoint_mem_lattice S hj.le x)⟩
  exact dataExtension_outerBlock S hj hRM (levelPoint_mem_lattice S hj.succ_le _) hSel.1 hSel.2 hMem

/-- The exterior coarse value of the comparison field is the mean
average of the normalised lower field on its two outer blocks. -/
theorem dataExtension_comparison_exterior_average {N : ℕ} [NeZero N]
    (S : SeqDom) {j : ℕ} (hj : j < S.k) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (V : LBond (S.truncate (j + 1)) → GLN[N]) (y : Level[S, j + 1]) (i : Fin 4)
    (hy : dataExtensionSelected S j y) (hy' : dataExtensionSelected S j (y + unit _ i)) :
    dataExtensionComparisonData S j V i y =
      avgM ((layerConfig (S.truncate (j + 1)) V j).gauge (dataExtensionLevelGauge S j V))
        (up (hS S) S.mT S.k j y) i (hS S) := by
  let high := S.truncate (j + 1)
  let v := dataExtensionLevelGauge S j V
  let u := dataExtensionGauge S j V
  let U : Config N (nn (hS S) S.mT S.k j) := layerConfig high V j
  let U' : Config N (nn (hS S) S.mT S.k j) := layerConfig high (gaugeLayerData high V u) j
  let z := up (hS S) S.mT S.k j y
  let q := (j + 1, levelPoint S (j + 1) y, i)
  have hStep := RetainedInteriorStraddling.levelPoint_step S hj.succ_le y i
  have hNo : ¬ SequenceIndex.IsLayerBond high q := by
    intro h
    obtain ⟨_, _, hEnds, _, _⟩ := h
    change levelPoint S (j + 1) y ∈ (S.truncate (j + 1)).Ω (j + 1) ∨
      levelPoint S (j + 1) y + step S (j + 1) i ∈ (S.truncate (j + 1)).Ω (j + 1) at hEnds
    rw [S.truncate_Ω_of_le (le_refl (j + 1))] at hEnds
    exact hEnds.elim hy.1 (fun he => hy'.1 (hStep.symm ▸ he))
  classical
  change (if hc : SequenceIndex.IsLayerBond high q then gaugeLayerData high V u ⟨q, hc⟩ else
      Mcfg (hS S) S.mT S.k (fun _ => True) (fun W : GLN[N] => LogM (W : Mat[N])) j U' i y) =
    avgM (U.gauge v) z i (hS S)
  rw [dite_eq_right hNo, Mcfg_LogM]
  have hn := RetainedInteriorAveragesStep.level_size S hj
  refine avgM_local (by omega : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j) fun ν x hx hx' => ?_
  have hA := dataExtension_outer_pair_region S hj hRM y i hy hy' hx
  have hB := dataExtension_outer_pair_region S hj hRM y i hy hy' hx'
  exact (dataExtension_layerConfig_agrees S le_rfl hj V u ν x (Or.inr ⟨hA.2.1, hB.2.1⟩)).symm.trans
    (dataExtension_layerConfig_outer S hj V ν x (Or.inl hA.1) hA.2.1 hB.2.1)

/-- The last-layer average bound compares the extended data with the
prescribed coarse bond in the actual extension gauge. -/
theorem dataExtension_last_layer_average {N : ℕ} [NeZero N] {G : GaugeGroup N}
    (S : SeqDom) {j : ℕ} (hj : j < S.k) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (V : LBond (S.truncate (j + 1)) → GLN[N]) (hV : ∀ c, V c ∈ G.carrier)
    {cax ε₁ : ℝ} (hε : 0 ≤ ε₁)
    (hOne : RetainedAxialSmallness.AxialOneBlockSmallnessAt G (hS S) .mean cax)
    (hSmall : (S.L : ℝ)^2 * ε₁ ≤ cax)
    (hP : ∀ i k x, IsDataPlaquette (S.truncate (j + 1)) j i k x →
      (∃ a b, levelPoint S j (dataCorner S j i k x a b) ∈ dataExtensionBoundary S (j + 1)) →
      hs ((plaq (dataAtLevel (S.truncate (j + 1)) V j) i k x : Mat[N]) - 1) ≤ ε₁)
    (hu : ∀ x, dataExtensionGauge S j V x ∈ G.carrier)
    (hAxis : ∀ y : Level[S, j + 1], dataExtensionSelected S j y →
      ∀ p : Pts (hS S), trans ((layerConfig (S.truncate (j + 1)) V j).gauge
        (dataExtensionLevelGauge S j V)) (up (hS S) S.mT S.k j y) (hS S) p = 1)
    (hLoop : 6 * (S.L : ℝ) * (59 * Real.sqrt N * ((S.L : ℝ)^2 * ε₁)) ≤ 1 / 2)
    (c : LBond (S.truncate (j + 1))) (hc : c.scale = j + 1) :
    let u := dataExtensionGauge S j V
    let W := dataExtensionLowerData S j V u
    ‖((dataExtensionAverage S j W c * (gaugeLayerData (S.truncate (j + 1)) V u c)⁻¹ : GLN[N]) :
      Mat[N]) - 1‖ ≤ 25 * (S.L : ℝ) * (59 * Real.sqrt N * ((S.L : ℝ)^2 * ε₁)) := by
  intro u W
  let high := S.truncate (j + 1)
  let yPhys : Torus[S] := c.val.2.1
  let y := crd S (j + 1) yPhys
  let i := c.val.2.2
  have hyOld : yPhys ∈ S.TL c.scale := c.property.2.1
  have hyLat : yPhys ∈ S.TL (j + 1) := by simpa only [hc] using hyOld
  have hY : levelPoint S (j + 1) y = yPhys := levelPoint_crd S hj.succ_le hyLat
  have hY' : levelPoint S (j + 1) (y + unit _ i) = yPhys + step S (j + 1) i := by
    rw [RetainedInteriorStraddling.levelPoint_step S (j := j + 1) (Nat.succ_le_of_lt hj), hY]
  have hEnds := c.property.2.2.1
  change yPhys ∈ (S.truncate (j + 1)).Ω c.scale ∨
    yPhys + step S c.scale i ∈ (S.truncate (j + 1)).Ω c.scale at hEnds
  rw [hc, S.truncate_Ω_of_le (le_refl (j + 1))] at hEnds
  have hIn : levelPoint S (j + 1) y ∈ S.Ω (j + 1) ∨
      levelPoint S (j + 1) (y + unit _ i) ∈ S.Ω (j + 1) := by
    rwa [hY, hY']
  let q := (j + 1, levelPoint high (j + 1) y, i)
  have hQ : q = c.val := Prod.ext hc.symm (Prod.ext hY rfl)
  have hData : layerConfig high V (j + 1) i y = V c := by
    classical
    change (if hq : SequenceIndex.IsLayerBond high q then V ⟨q, hq⟩ else 1) = V c
    split
    · exact congrArg V (Subtype.ext hQ)
    · rename_i hNo
      exact (hNo (hQ.symm ▸ c.property)).elim
  have hFixed (p : Torus[S]) (hp : p ∈ S.TL (j + 1)) : u (crd S 0 p) = 1 := by
    apply dataExtensionGauge_coarse_fixed S hj V
    rw [ef_crd0 S (T_zero_of_mem S hp)]
    exact hp
  have hBend : S.bend c.scale yPhys i ∈ S.TL (j + 1) := by
    have hBendOld : S.bend c.scale yPhys i ∈ S.TL c.scale := S.bend_mem hyOld i
    rwa [hc] at hBendOld ⊢
  have hGauge : gaugeLayerData high V u c = V c := by
    change u (crd S 0 c.val.2.1) * V c * (u (crd S 0 (S.bend c.scale c.val.2.1 i)))⁻¹ = _
    rw [hFixed _ hyLat, hFixed _ hBend, one_mul, _root_.inv_one, mul_one]
  have h := dataExtension_active_pair_average_bound S hj hRM V hV hε hOne hSmall hP hu hAxis y i hIn hLoop
  dsimp only at h
  rw [hData] at h
  rw [hGauge]
  exact h

private theorem dataExtension_levelGauge_mem {N : ℕ} {G : GaugeGroup N} (S : SeqDom) {j : ℕ}
    (hj : j ≤ S.k) (V : LBond (S.truncate (j + 1)) → GLN[N])
    (hu : ∀ x, dataExtensionGauge S j V x ∈ G.carrier) (z : Level[S, j]) :
    dataExtensionLevelGauge S j V z ∈ G.carrier := by
  have h := hu (crd S 0 (levelPoint S j z))
  rwa [dataExtensionGauge_at_level S hj V z] at h

/-- On a coarse bond meeting the removed domain, the comparison data read
the unchanged upper prescription. -/
theorem dataExtension_comparison_at_active {N : ℕ} [NeZero N] (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (V : LBond (S.truncate (j + 1)) → GLN[N]) (i : Fin 4) (y : Level[S, j + 1])
    (hIn : levelPoint S (j + 1) y ∈ S.Ω (j + 1) ∨
      levelPoint S (j + 1) (y + unit _ i) ∈ S.Ω (j + 1)) :
    dataExtensionComparisonData S j V i y = layerConfig (S.truncate (j + 1)) V (j + 1) i y := by
  let high := S.truncate (j + 1)
  let u := dataExtensionGauge S j V
  have hStep := RetainedInteriorStraddling.levelPoint_step S hj.succ_le y i
  have hc := (dataExtension_bond_at_truncation S (j + 1) hj.succ_le (levelPoint S (j + 1) y) i).mpr
    ⟨levelPoint_mem_lattice S hj.succ_le y, hStep ▸ hIn⟩
  unfold dataExtensionComparisonData
  rw [dataExtension_dataAtLevel_on_layer high (gaugeLayerData high V u) (j + 1) i y hc,
    layerConfig_gauge_at_bond high V u i y hc]
  have hOne (z : Level[S, j + 1]) : u (SFCov.ups (hS S) S.mT S.k (j + 1) z) = 1 := by
    rw [fineAtLevel S (j := j + 1) (Nat.succ_le_of_lt hj) z]
    apply dataExtensionGauge_coarse_fixed S hj V
    have hLat := levelPoint_mem_lattice S (j := j + 1) (Nat.succ_le_of_lt hj) z
    rw [ef_crd0 S (T_zero_of_mem S hLat)]
    exact hLat
  change u (SFCov.ups (hS S) S.mT S.k (j + 1) y) * layerConfig high V (j + 1) i y *
      (u (SFCov.ups (hS S) S.mT S.k (j + 1) (y + unit (nn (hS S) S.mT S.k (j + 1)) i)))⁻¹ = _
  rw [hOne y, hOne (y + unit (nn (hS S) S.mT S.k (j + 1)) i), one_mul, _root_.inv_one, mul_one]

/-- The newly prescribed lower bonds agree with the straight extension of
the comparison field. -/
theorem dataExtension_new_bond_comparison {N : ℕ} [NeZero N] (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (V : LBond (S.truncate (j + 1)) → GLN[N]) (i : Fin 4) (x : Level[S, j])
    (hIn : levelPoint S j x ∈ S.Ω (j + 1) ∨ levelPoint S j (x + unit _ i) ∈ S.Ω (j + 1)) :
    layerConfig (S.truncate j) (dataExtensionLowerData S j V (dataExtensionGauge S j V)) j i x =
      RetainedChainTransport.straightExtension (hS S) S.mT S.k (j + 1)
        (dataExtensionComparisonData S j V) j i x := by
  rw [dataExtension_layerConfig_new S hj V _ i x hIn]
  unfold RetainedChainTransport.straightExtension
  rw [dataExtension_coarseCentre, dataExtension_coarseCentre]
  by_cases he : parent S j x = parent S j (x + unit _ i)
  · rw [ite_eq_left he, ite_eq_left he]
  rw [ite_eq_right he, ite_eq_right he]
  have hp := (parent_neighbour S hj x i).resolve_left (Ne.symm he)
  have hInside := hIn.imp ((parent_mem_Ω_iff S hj x).mpr) ((parent_mem_Ω_iff S hj (x + unit _ i)).mpr)
  rw [hp] at hInside
  exact (dataExtension_comparison_at_active S hj V i (parent S j x) hInside).symm

private theorem dataExtension_normalised_field_mem {N : ℕ} {G : GaugeGroup N} (S : SeqDom)
    {j : ℕ} (hj : j ≤ S.k) (V : LBond (S.truncate (j + 1)) → GLN[N])
    (hV : ∀ c, V c ∈ G.carrier) (hu : ∀ x, dataExtensionGauge S j V x ∈ G.carrier) :
    LatticeKappa.IsGField G ((layerConfig (S.truncate (j + 1)) V j).gauge
      (dataExtensionLevelGauge S j V)) := by
  have hv := dataExtension_levelGauge_mem S hj V hu
  intro i x
  exact G.carrier.mul_mem
    (G.carrier.mul_mem (hv x) (dataExtension_layerConfig_mem G (S.truncate (j + 1)) V hV j i x))
    (G.carrier.inv_mem (hv (x + unit _ i)))

private theorem dataExtension_plaquettes_under_gauge {N n : ℕ} [NeZero n] {G : GaugeGroup N}
    (U : Config N n) (v : Site n → GLN[N]) (hv : ∀ x, v x ∈ G.carrier)
    (B : Set (Site n)) {ε : ℝ} (hP : PlaqBoundHS U B ε) :
    PlaqBoundHS (U.gauge v) B ε := by
  intro i k x hx
  rw [plaq_gauge]
  change hs (Ad (v x) (plaq U i k x : Mat[N]) - 1) ≤ ε
  rw [Ad_sub_one, GaugeGroup.hs_Ad (hv x)]
  exact hP i k x hx

/-- The straight comparison with two selected outer blocks has a
group-valued seam and the stated error on each bond of the pair. -/
theorem dataExtension_outer_pair_bound {N : ℕ} [NeZero N] {G : GaugeGroup N}
    (S : SeqDom) {j : ℕ} (hj : j < S.k) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (V : LBond (S.truncate (j + 1)) → GLN[N]) (hV : ∀ c, V c ∈ G.carrier)
    {cax ε₁ : ℝ} (hε : 0 ≤ ε₁)
    (hTwo : RetainedAxialSmallness.MeanAxialSmallnessAt G (hS S) cax)
    (hSmall : (S.L : ℝ)^2 * ε₁ ≤ cax)
    (hAvg : ∀ (U : Config N (nn (hS S) S.mT S.k j)), LatticeKappa.IsGField G U →
      ∀ (z : Level[S, j]) (i : Fin 4),
        PlaqBoundHS U (RetainedAxialSmallness.twoBlocks z (hS S) i) ε₁ → avgM U z i (hS S) ∈ G.carrier)
    (hP : ∀ i k x, IsDataPlaquette (S.truncate (j + 1)) j i k x →
      (∃ a b, levelPoint S j (dataCorner S j i k x a b) ∈ dataExtensionBoundary S (j + 1)) →
      hs ((plaq (dataAtLevel (S.truncate (j + 1)) V j) i k x : Mat[N]) - 1) ≤ ε₁)
    (hu : ∀ x, dataExtensionGauge S j V x ∈ G.carrier)
    (hAxis : ∀ y : Level[S, j + 1], dataExtensionSelected S j y →
      ∀ p : Pts (hS S), trans ((layerConfig (S.truncate (j + 1)) V j).gauge
        (dataExtensionLevelGauge S j V)) (up (hS S) S.mT S.k j y) (hS S) p = 1)
    (y : Level[S, j + 1]) (i : Fin 4) (hy : dataExtensionSelected S j y)
    (hy' : dataExtensionSelected S j (y + unit _ i)) :
    let z := up (hS S) S.mT S.k j y
    let U := (layerConfig (S.truncate (j + 1)) V j).gauge (dataExtensionLevelGauge S j V)
    let Z := dataExtensionComparisonData S j V
    Z i y ∈ G.carrier ∧
    ∀ ν x, (AxialReference.Bm z (hS S) x ∨ AxialReference.Bp z (hS S) i x) →
      (AxialReference.Bm z (hS S) (x + unit _ ν) ∨ AxialReference.Bp z (hS S) i (x + unit _ ν)) →
      let W := RetainedChainTransport.straightExtension (hS S) S.mT S.k (j + 1) Z j
      W ν x ∈ G.carrier ∧ ‖((U ν x * (W ν x)⁻¹ : GLN[N]) : Mat[N]) - 1‖ ≤
        59 * Real.sqrt N * ((S.L : ℝ)^2 * ε₁) := by
  intro z U Z
  let B := RetainedAxialSmallness.twoBlocks z (hS S) i
  let Vj : Config N (nn (hS S) S.mT S.k j) := layerConfig (S.truncate (j + 1)) V j
  let v := dataExtensionLevelGauge S j V
  let U' : Config N (nn (hS S) S.mT S.k j) := Vj.gauge v
  have hU : LatticeKappa.IsGField G U' := dataExtension_normalised_field_mem S hj.le V hV hu
  have hn := RetainedInteriorAveragesStep.level_size S hj
  have hB (x : Level[S, j]) (hx : x ∈ B) :=
    dataExtension_outer_pair_region S hj hRM y i hy hy'
      (RetainedAxialSmallness.twoBlocks_endpoints hn hx)
  have hPV : PlaqBoundHS Vj B ε₁ :=
    dataExtension_oldRegion_plaquettes S hj B (fun {x} hx => hB x hx) V ε₁ hε hP
  have hPU : PlaqBoundHS U' B ε₁ :=
    dataExtension_plaquettes_under_gauge Vj v (dataExtension_levelGauge_mem S hj.le V hu) B hPV
  have hAvgEq : Z i y = avgM U' z i (hS S) := dataExtension_comparison_exterior_average S hj hRM V y i hy hy'
  have hZ : Z i y ∈ G.carrier := hAvgEq.symm ▸ hAvg U' hU z i hPU
  have hRight : ∀ p : Pts (hS S),
      trans U' (RetainedAxialSmallness.nextCentre z (hS S) i) (hS S) p = 1 := by
    change ∀ p : Pts (hS S), trans U' (cPlus z i (hS S)) (hS S) p = 1
    have hCentre : cPlus z i (hS S) = up (hS S) S.mT S.k j (y + unit _ i) :=
      SFCov.ofs_up_single (hS S) S.mT S.k j hj y i
    rw [hCentre]
    exact hAxis (y + unit _ i) hy'
  have hRatio := dataExtension_two_block_bond_bound U' hU z (hS S) i
    hTwo hn hε (by rwa [← L_eq S]) hPU (hAxis y hy) hRight (hAvg U' hU z i hPU)
  refine ⟨hZ, fun ν x hx hx' => ?_⟩
  have hMem (w : Level[S, j]) (hw : AxialReference.Bm z (hS S) w ∨ AxialReference.Bp z (hS S) i w) :
      w ∈ B := by
    refine ⟨AxialReference.rep z (hS S) w, ?_, (StraightExtension.ofs_rep z (hS S) w).symm⟩
    exact hw.elim AxialReference.inBox_M AxialReference.inBox_P
  have hEq := dataExtension_straight_on_pair S hj Z y i ν x hx hx'
  change (RetainedChainTransport.straightExtension (hS S) S.mT S.k (j + 1) Z j ν x ∈ G.carrier) ∧
    ‖((U' ν x * (RetainedChainTransport.straightExtension (hS S) S.mT S.k (j + 1) Z j ν x)⁻¹ :
      GLN[N]) : Mat[N]) - 1‖ ≤ _
  rw [hEq]
  have hReference : LatticeKappa.IsGField G (AxialReference.V0 z (hS S) i (Z i y)) :=
    AxialReference.V0_mem hZ
  refine ⟨hReference ν x, ?_⟩
  rw [hAvgEq]
  have hLocal := hRatio ⟨x, ν, true⟩ (hMem x hx) (hMem _ hx')
  rw [← L_eq S] at hLocal
  exact hLocal

private theorem dataExtension_selected_child_region (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) (x : Level[S, j])
    (hx : dataExtensionSelected S j (parent S j x)) :
    levelPoint S j x ∈ S.Ω j ∧ levelPoint S j x ∉ S.Ω (j + 1) ∧
      levelPoint S j x ∈ dataExtensionBoundary S (j + 1) :=
  dataExtension_outerBlock S hj hRM (levelPoint_mem_lattice S hj.succ_le _) hx.1 hx.2
    (S.mem_Δy.mpr ⟨parent_cell S hj x, T_zero_of_mem S (levelPoint_mem_lattice S hj.le x)⟩)

/-- The old data on a bond between selected outer sites are close to
the straight comparison. The comparison bond is group-valued. -/
theorem dataExtension_exterior_bond_comparison {N : ℕ} [NeZero N] {G : GaugeGroup N}
    (S : SeqDom) {j : ℕ} (hj : j < S.k) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (V : LBond (S.truncate (j + 1)) → GLN[N]) (hV : ∀ c, V c ∈ G.carrier)
    {cOne cTwo ε₁ : ℝ} (hε : 0 ≤ ε₁)
    (hOne : RetainedAxialSmallness.AxialOneBlockSmallnessAt G (hS S) .mean cOne)
    (hTwo : RetainedAxialSmallness.MeanAxialSmallnessAt G (hS S) cTwo)
    (hsOne : (S.L : ℝ)^2 * ε₁ ≤ cOne) (hsTwo : (S.L : ℝ)^2 * ε₁ ≤ cTwo)
    (hAvg : ∀ (U : Config N (nn (hS S) S.mT S.k j)), LatticeKappa.IsGField G U →
      ∀ (z : Level[S, j]) (i : Fin 4),
        PlaqBoundHS U (RetainedAxialSmallness.twoBlocks z (hS S) i) ε₁ → avgM U z i (hS S) ∈ G.carrier)
    (hP : ∀ i k x, IsDataPlaquette (S.truncate (j + 1)) j i k x →
      (∃ a b, levelPoint S j (dataCorner S j i k x a b) ∈ dataExtensionBoundary S (j + 1)) →
      hs ((plaq (dataAtLevel (S.truncate (j + 1)) V j) i k x : Mat[N]) - 1) ≤ ε₁)
    (hu : ∀ x, dataExtensionGauge S j V x ∈ G.carrier)
    (hAxis : ∀ y : Level[S, j + 1], dataExtensionSelected S j y →
      ∀ p : Pts (hS S), trans ((layerConfig (S.truncate (j + 1)) V j).gauge
        (dataExtensionLevelGauge S j V)) (up (hS S) S.mT S.k j y) (hS S) p = 1)
    (ν : Fin 4) (x : Level[S, j]) (hx : dataExtensionSelected S j (parent S j x))
    (hx' : dataExtensionSelected S j (parent S j (x + unit _ ν))) :
    let u := dataExtensionGauge S j V
    let W := layerConfig (S.truncate j) (dataExtensionLowerData S j V u) j
    let F := RetainedChainTransport.straightExtension (hS S) S.mT S.k (j + 1)
      (dataExtensionComparisonData S j V) j
    F ν x ∈ G.carrier ∧ ‖((W ν x * (F ν x)⁻¹ : GLN[N]) : Mat[N]) - 1‖ ≤
      59 * Real.sqrt N * ((S.L : ℝ)^2 * ε₁) := by
  intro u W F
  let y := parent S j x
  let z := up (hS S) S.mT S.k j y
  let Vj : Config N (nn (hS S) S.mT S.k j) := layerConfig (S.truncate (j + 1)) V j
  let v := dataExtensionLevelGauge S j V
  let U := Vj.gauge v
  have hU : LatticeKappa.IsGField G U := dataExtension_normalised_field_mem S hj.le V hV hu
  have hA := dataExtension_selected_child_region S hj hRM x hx
  have hB := dataExtension_selected_child_region S hj hRM (x + unit _ ν) hx'
  have hOld : W ν x = U ν x :=
    dataExtension_layerConfig_outer S hj V ν x (Or.inl hA.1) hA.2.1 hB.2.1
  by_cases hSame : parent S j (x + unit _ ν) = y
  · have hRef : F ν x = 1 := by
      dsimp only [F, RetainedChainTransport.straightExtension]
      rw [dataExtension_coarseCentre, dataExtension_coarseCentre, hSame]
      exact ite_eq_left rfl
    refine ⟨hRef.symm ▸ G.carrier.one_mem, ?_⟩
    rw [hOld, hRef, _root_.inv_one, mul_one]
    have hP₀ := dataExtension_outerBlock_plaquettes S hj hRM y hx.1 hx.2 V ε₁ hε hP
    have hP₁ := dataExtension_plaquettes_under_gauge Vj v
      (dataExtension_levelGauge_mem S hj.le V hu)
      (RetainedCloseTransports.block z (hS S)) hP₀
    exact dataExtension_one_block_bond_bound S hj U hU hε hOne hsOne ν x
      hSame hP₁ (hAxis y hx)
  have hNext : parent S j (x + unit _ ν) = y + unit _ ν :=
    (parent_neighbour S hj x ν).resolve_left hSame
  have hNextSelected : dataExtensionSelected S j (y + unit _ ν) := hNext ▸ hx'
  have hn := RetainedInteriorAveragesStep.level_size S hj
  have hn₂ : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j := by omega
  have hLeft : AxialReference.Bm z (hS S) x := by
    rw [parentCoordinate_eq_ofs S hj x]
    exact AxialReference.bm_ofs hn₂ (offP_inM _ _)
  have hRight : AxialReference.Bp z (hS S) ν (x + unit _ ν) := by
    rw [parentCoordinate_eq_ofs S hj (x + unit _ ν), hNext,
      ← SFCov.ofs_up_single (hS S) S.mT S.k j hj y ν, ofs_ofs]
    exact AxialReference.bp_ofs hn₂ (AxialReference.inP_shift (offP_inM _ _))
  have h := (dataExtension_outer_pair_bound S hj hRM V hV hε hTwo hsTwo hAvg hP hu hAxis
    y ν hx hNextSelected).2 ν x (Or.inl hLeft) (Or.inr hRight)
  rw [hOld]
  exact h

private theorem dataExtension_plaquette_corner_region (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) {i k : Fin 4} (hik : i ≠ k) (x : Level[S, j])
    (hIn : ∃ a b, levelPoint S j (dataCorner S j i k x a b) ∈ S.Ω (j + 1))
    (a b : Bool) :
    let w := dataCorner S j i k x a b
    levelPoint S j w ∈ S.Ω j ∧
      (levelPoint S j w ∉ S.Ω (j + 1) → dataExtensionSelected S j (parent S j w)) := by
  intro w
  obtain ⟨a', b', hIn⟩ := hIn
  let p := levelPoint S j (dataCorner S j i k x a' b')
  let q := levelPoint S j w
  let y := levelPoint S (j + 1) (parent S j w)
  let aₘ := sp S.L S.k (j + 1)
  have ha : 0 < aₘ := Lattices.sp_pos S.Lpos _
  have hDist : dist q p ≤ aₘ :=
    (dist_dataCorners_le S hj.le hik x a b a' b').trans (S.sp_mono j.le_succ)
  have hOut : q ∈ S.Ω j := by
    have hNear : dist q p < 4 * aₘ := hDist.trans_lt (by linarith only [ha])
    have h := S.layer_bonds_i (c := 4) (by exact_mod_cast hRM) (Nat.succ_le_of_lt hj) hIn hNear
    simpa only [Nat.succ_sub_one] using h
  refine ⟨hOut, fun h => ⟨fun hy => h ((parent_mem_Ω_iff S hj w).mp hy), ?_⟩⟩
  have hParent : dist q y ≤ aₘ / 2 := Metric.mem_closedBall.mp (parent_cell S hj w)
  have hNear : dist y p ≤ aₘ / 2 + aₘ := (dist_triangle y q p).trans
    (add_le_add ((dist_comm q y) ▸ hParent) hDist)
  exact ⟨p, hIn, hNear.trans (by linarith only [ha])⟩

private theorem dataExtension_lower_plaquette_is_layer {N : ℕ} (S : SeqDom) {j : ℕ} (hj : j ≤ S.k)
    (W : LBond (S.truncate j) → GLN[N]) (i k : Fin 4) (x : Level[S, j])
    (hCorners : PlaqIn {w : Level[S, j] | levelPoint S j w ∈ S.Ω j} i k x) :
    plaq (dataAtLevel (S.truncate j) W j) i k x = plaq (layerConfig (S.truncate j) W j) i k x := by
  let low := S.truncate j
  have hEdge (μ : Fin 4) (z : Level[S, j]) (hz : levelPoint S j z ∈ S.Ω j) :
      dataAtLevel low W j μ z = layerConfig low W j μ z :=
    dataExtension_dataAtLevel_on_layer low W j μ z
      ((dataExtension_bond_at_truncation S j hj _ μ).mpr
        ⟨levelPoint_mem_lattice S hj z, Or.inl hz⟩)
  exact SmallPlaquettes.plaq_congr _ _ i k x
    (hEdge i x hCorners.1) (hEdge k (x + unit _ i) hCorners.2.1)
    (hEdge i (x + unit _ k) hCorners.2.2.1) (hEdge k x hCorners.1)

/-- A straight comparison plaquette which projects to a coarse square
inherits any bound on that coarse data plaquette. -/
theorem dataExtension_comparison_plaquette_bound {N : ℕ} [NeZero N] {G : GaugeGroup N}
    (S : SeqDom) {j : ℕ} (hj : j < S.k) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (V : LBond (S.truncate (j + 1)) → GLN[N])
    (hu : ∀ w, dataExtensionGauge S j V w ∈ G.carrier)
    {i k : Fin 4} (hik : i ≠ k) (x : Level[S, j])
    (hIn : ∃ a b, levelPoint S j (dataCorner S j i k x a b) ∈ S.Ω (j + 1)) {e : ℝ} (he : 0 ≤ e)
    (hP : ∀ t : Level[S, j + 1], IsDataPlaquette (S.truncate (j + 1)) (j + 1) i k t →
      (∀ a b, parent S j (dataCorner S j i k x a b) = dataCorner S (j + 1) i k t a b) →
      hs ((plaq (dataAtLevel (S.truncate (j + 1)) V (j + 1)) i k t : Mat[N]) - 1) ≤ e) :
    let Z := dataExtensionComparisonData S j V
    let F := RetainedChainTransport.straightExtension (hS S) S.mT S.k (j + 1) Z j
    hs ((plaq F i k x : Mat[N]) - 1) ≤ e := by
  intro Z F
  rcases dataExtension_straight_plaquette S hj Z hik x with ⟨_, hFlat⟩ | ⟨⟨hi, hk⟩, hProj⟩
  · rw [hFlat, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
    exact he
  let t := parent S j x
  have hTop : parent S j (x + unit _ i + unit _ k) = t + unit _ i + unit _ k := by
    rw [dataExtension_parent_diagonal S j x hik, hi, hk]
    change (t + unit _ i) + (t + unit _ k) - t = _
    abel
  have hCorners (a b : Bool) : parent S j (dataCorner S j i k x a b) =
      dataCorner S (j + 1) i k t a b := by
    cases a <;> cases b
    · simp only [dataCorner, Bool.false_eq_true, ite_false, add_zero, t]
    · simpa only [dataCorner, Bool.false_eq_true, ite_false, ite_true, add_zero] using hk
    · simpa only [dataCorner, Bool.false_eq_true, ite_false, ite_true, add_zero] using hi
    · simpa only [dataCorner, ite_true] using hTop
  have hOld : IsDataPlaquette (S.truncate (j + 1)) (j + 1) i k t := by
    refine ⟨hj.succ_le, hik, ?_, fun _ _ => ?_⟩
    · obtain ⟨a, b, hab⟩ := hIn
      refine ⟨a, b, ?_⟩
      rw [S.truncate_Ω_of_le (le_refl (j + 1))]
      change levelPoint S (j + 1) (dataCorner S (j + 1) i k t a b) ∈ S.Ω (j + 1)
      rw [← hCorners a b]
      exact (parent_mem_Ω_iff S hj _).mpr hab
    · rw [S.truncate_Ω_of_lt (Nat.lt_succ_self (j + 1))]
      exact Set.notMem_empty _
  rw [hProj]
  let high := S.truncate (j + 1)
  let u := dataExtensionGauge S j V
  have hGauge := dataPlaquette_gauge high V u hRM (j + 1) i k t hOld
  change plaq Z i k t = _ at hGauge
  rw [hGauge]
  let w := crd S 0 (levelPoint S (j + 1) t)
  have hw : u w ∈ G.carrier := hu w
  change hs (Ad (u w)
    (plaq (dataAtLevel high V (j + 1)) i k t : Mat[N]) - 1) ≤ e
  rw [Ad_sub_one, GaugeGroup.hs_Ad hw]
  exact hP t hOld hCorners

private theorem dataExtension_plaqPath_ends {n : ℕ} [NeZero n] {D : Set (Site n)}
    {i k : Fin 4} {x : Site n} (hP : PlaqIn D i k x) {b : Bond n} (hb : b ∈ plaqPath i k x) :
    b.site ∈ D ∧ b.plus ∈ D := by
  simp only [plaqPath, List.mem_cons, List.mem_nil_iff, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact ⟨hP.1, hP.2.1⟩
  · exact ⟨hP.2.1, hP.2.2.2⟩
  · refine ⟨hP.2.2.2, ?_⟩
    change x + unit _ i + unit _ k - unit _ i ∈ D
    rw [show x + unit _ i + unit _ k - unit _ i = x + unit _ k by abel]
    exact hP.2.2.1
  · refine ⟨hP.2.2.1, ?_⟩
    change x + unit _ k - unit _ k ∈ D
    rw [add_sub_cancel_right]
    exact hP.1

private theorem dataExtension_local_oriented_data {N n : ℕ} [NeZero n] (U W : Config N n)
    (D : Set (Site n)) {d : ℝ}
    (h : ∀ i x, x ∈ D → x + unit _ i ∈ D →
      IsU (U i x) ∧ IsU (W i x) ∧ ‖((U i x * (W i x)⁻¹ : GLN[N]) : Mat[N]) - 1‖ ≤ d)
    (b : Bond n) (hb : b.site ∈ D) (hb' : b.plus ∈ D) :
    (IsU (U.val b) ∧ IsU (W.val b)) ∧ ‖((U.val b * (W.val b)⁻¹ : GLN[N]) : Mat[N]) - 1‖ ≤ d := by
  rcases b with ⟨x, i, e⟩
  cases e
  · change x - unit _ i ∈ D at hb'
    have hEnd : x - unit _ i + unit _ i ∈ D := by rw [sub_add_cancel]; exact hb
    have hPos := h i _ hb' hEnd
    refine ⟨⟨hPos.1.inv, hPos.2.1.inv⟩, ?_⟩
    change ‖(((U i (x - unit _ i))⁻¹ * ((W i (x - unit _ i))⁻¹)⁻¹ : GLN[N]) : Mat[N]) - 1‖ ≤ d
    rw [_root_.inv_inv, dataExtension_inverse_ratio hPos.1 hPos.2.1]
    exact hPos.2.2
  · have hPos := h i x hb hb'
    exact ⟨⟨hPos.1, hPos.2.1⟩, hPos.2.2⟩

/-- The old, inner and mixed plaquettes of the extended data satisfy the
regularity bound at the actual lower truncation. -/
theorem dataExtension_regular_lower_data_on {N : ℕ} [NeZero N] {G : GaugeGroup N}
    (S : SeqDom) {j : ℕ} (hj : j < S.k) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (Z : Set Torus[S]) (hTopCorners : ∀ i k (x : Level[S, j + 1]),
      IsDataPlaquette (S.truncate (j + 1)) (j + 1) i k x →
      ∀ a b, levelPoint S (j + 1) (dataCorner S (j + 1) i k x a b) ∈ Z)
    (V : LBond (S.truncate (j + 1)) → GLN[N]) (hV : ∀ c, V c ∈ G.carrier)
    {cOne cTwo εOuter ε₁ : ℝ} (hε : 0 ≤ ε₁) (hεOuter : 0 ≤ εOuter)
    (hOne : RetainedAxialSmallness.AxialOneBlockSmallnessAt G (hS S) .mean cOne)
    (hTwo : RetainedAxialSmallness.MeanAxialSmallnessAt G (hS S) cTwo)
    (hsOne : (S.L : ℝ)^2 * ε₁ ≤ cOne) (hsTwo : (S.L : ℝ)^2 * ε₁ ≤ cTwo)
    (hAvg : ∀ (U : Config N (nn (hS S) S.mT S.k j)), LatticeKappa.IsGField G U →
      ∀ (z : Level[S, j]) (i : Fin 4),
        PlaqBoundHS U (RetainedAxialSmallness.twoBlocks z (hS S) i) ε₁ → avgM U z i (hS S) ∈ G.carrier)
    (hReg : RegularDataOn (S.truncate (j + 1)) Z V εOuter)
    (hP : ∀ l i k (x : Level[S, l]), IsDataPlaquette (S.truncate (j + 1)) l i k x →
      (∃ a b, levelPoint S l (dataCorner S l i k x a b) ∈ dataExtensionBoundary S (j + 1)) →
      hs ((plaq (dataAtLevel (S.truncate (j + 1)) V l) i k x : Mat[N]) - 1) ≤ ε₁)
    (hu : ∀ x, dataExtensionGauge S j V x ∈ G.carrier)
    (hAxis : ∀ y : Level[S, j + 1], dataExtensionSelected S j y →
      ∀ p : Pts (hS S), trans ((layerConfig (S.truncate (j + 1)) V j).gauge
        (dataExtensionLevelGauge S j V)) (up (hS S) S.mT S.k j y) (hS S) p = 1) :
    RegularDataOn (S.truncate j) Z (dataExtensionLowerData S j V (dataExtensionGauge S j V))
      (max εOuter ((1 + 4 * (59 * Real.sqrt N) * (S.L : ℝ)^2) * ε₁)) := by
  classical
  let low := S.truncate j
  let high := S.truncate (j + 1)
  let u := dataExtensionGauge S j V
  let E := dataExtensionLowerData S j V u
  let bound := max εOuter ((1 + 4 * (59 * Real.sqrt N) * (S.L : ℝ)^2) * ε₁)
  change ∀ l i k (x : Level[S, l]), IsDataPlaquette low l i k x →
    (∀ a b, levelPoint S l (dataCorner S l i k x a b) ∈ Z) →
    hs ((plaq (dataAtLevel low E l) i k x : Mat[N]) - 1) ≤ bound
  intro l i k x hp hCornersZ
  have hTop : l ≤ j := by
    obtain ⟨a, b, h⟩ := hp.2.2.1
    by_contra! hlt
    change levelPoint S l (dataCorner S l i k x a b) ∈ (S.truncate j).Ω l at h
    rw [S.truncate_Ω_of_lt hlt] at h
    exact Set.notMem_empty _ h
  have hRM₂ : 2 * S.L ≤ S.R * S.L ^ S.mM := (Nat.mul_le_mul_right S.L (by decide : 2 ≤ 4)).trans hRM
  by_cases hOut : ∀ a b, levelPoint S l (dataCorner S l i k x a b) ∉ S.Ω (j + 1)
  · obtain ⟨hOld, hConj⟩ := dataExtension_outer_data_plaquette S hj hRM₂ V u l i k x hp hOut
    rw [hConj]
    change hs (Ad (u (crd S 0 (levelPoint S l x))) (plaq (dataAtLevel high V l) i k x : Mat[N]) - 1) ≤ bound
    rw [Ad_sub_one, GaugeGroup.hs_Ad (hu _)]
    exact (hReg l i k x hOld hCornersZ).trans (le_max_left _ _)
  have hTopEq : l = j := by
    apply le_antisymm hTop (Nat.le_of_not_gt ?_)
    intro hlt
    apply hOut
    intro a b h
    have hNext := hp.2.2.2 a b
    change levelPoint S l (dataCorner S l i k x a b) ∉ (S.truncate j).Ω (l + 1) at hNext
    rw [S.truncate_Ω_of_le (Nat.succ_le_of_lt hlt)] at hNext
    exact hNext (S.Ω_anti (Nat.succ_le_succ hTop) h)
  subst l
  have hInside : ∃ a b, levelPoint S j (dataCorner S j i k x a b) ∈ S.Ω (j + 1) := by
    simpa only [not_forall, not_not] using hOut
  have hik := hp.2.1
  let inside := ∀ a b, levelPoint S j (dataCorner S j i k x a b) ∈ S.Ω (j + 1)
  let e := if inside then εOuter else ε₁
  let d₀ := 59 * Real.sqrt N * ((S.L : ℝ)^2 * ε₁)
  let d := if inside then 0 else d₀
  have he : 0 ≤ e := by dsimp only [e]; split <;> assumption
  have hd₀ : 0 ≤ d₀ := by dsimp only [d₀]; positivity
  have hd : 0 ≤ d := by dsimp only [d]; split <;> first | exact le_rfl | exact hd₀
  let D : Set (Level[S, j]) := {w | ∃ a b, w = dataCorner S j i k x a b}
  have hCorners : PlaqIn D i k x := by
    refine ⟨⟨false, false, ?_⟩, ⟨true, false, ?_⟩, ⟨false, true, ?_⟩, ⟨true, true, ?_⟩⟩ <;>
      simp only [dataCorner, Bool.false_eq_true, ite_true, ite_false, add_zero]
  have hRegCorner (w : Level[S, j]) (hw : w ∈ D) :
      levelPoint S j w ∈ S.Ω j ∧
        (levelPoint S j w ∉ S.Ω (j + 1) → dataExtensionSelected S j (parent S j w)) := by
    obtain ⟨a, b, rfl⟩ := hw
    exact dataExtension_plaquette_corner_region S hj hRM hik x hInside a b
  let W : Config N (nn (hS S) S.mT S.k j) := layerConfig low E j
  let F := RetainedChainTransport.straightExtension (hS S) S.mT S.k (j + 1)
    (dataExtensionComparisonData S j V) j
  have hComp : hs ((plaq F i k x : Mat[N]) - 1) ≤ e := by
    refine dataExtension_comparison_plaquette_bound S hj hRM₂ V hu hik x hInside he ?_
    intro t ht hMap
    by_cases hAll : inside
    · have heq : e = εOuter := ite_eq_left hAll
      rw [heq]
      exact hReg (j + 1) i k t ht (hTopCorners i k t ht)
    have hSomeOut : ∃ a b, levelPoint S j (dataCorner S j i k x a b) ∉ S.Ω (j + 1) := by
      simpa only [inside, not_forall] using hAll
    obtain ⟨a, b, hOneIn⟩ := hInside
    obtain ⟨a', b', hOneOut⟩ := hSomeOut
    let y := levelPoint S (j + 1) (dataCorner S (j + 1) i k t a b)
    let y' := levelPoint S (j + 1) (dataCorner S (j + 1) i k t a' b')
    have hParentIn : y ∈ S.Ω (j + 1) := by
      dsimp only [y]
      rw [← hMap a b]
      exact (parent_mem_Ω_iff S hj _).mpr hOneIn
    have hParentOut : y' ∉ S.Ω (j + 1) := by
      dsimp only [y']
      rw [← hMap a' b']
      exact fun hz => hOneOut ((parent_mem_Ω_iff S hj _).mp hz)
    have hDist : dist y y' ≤ sp S.L S.k (j + 1) :=
      dist_dataCorners_le S (j := j + 1) (Nat.succ_le_of_lt hj) hik t a b a' b'
    have hRadius : 0 < sp S.L S.k (j + 1) := Lattices.sp_pos S.Lpos _
    have hBoundary : y ∈ dataExtensionBoundary S (j + 1) :=
      ⟨⟨y, hParentIn, by rw [dist_self]; positivity⟩,
        ⟨y', hParentOut, hDist.trans (by linarith only [hRadius])⟩⟩
    have heq : e = ε₁ := ite_eq_right hAll
    rw [heq]
    exact hP (j + 1) i k t ht ⟨a, b, hBoundary⟩
  have hW : LatticeKappa.IsGField G W :=
    dataExtension_layerConfig_mem G low E (dataExtensionLowerData_mem G S j V hV u hu) j
  have hPos (ν : Fin 4) (w : Level[S, j]) (hw : w ∈ D) (hw' : w + unit _ ν ∈ D) :
      IsU (W ν w) ∧ IsU (F ν w) ∧ ‖((W ν w * (F ν w)⁻¹ : GLN[N]) : Mat[N]) - 1‖ ≤ d := by
    refine ⟨hW.gauge ν w, ?_⟩
    by_cases hwIn : levelPoint S j w ∈ S.Ω (j + 1) ∨ levelPoint S j (w + unit _ ν) ∈ S.Ω (j + 1)
    · have hBond : W ν w = F ν w := dataExtension_new_bond_comparison S hj V ν w hwIn
      rw [← hBond, mul_inv_cancel, Units.val_one, sub_self, norm_zero]
      exact ⟨hW.gauge ν w, hd⟩
    have hs := (hRegCorner w hw).2 (not_or.mp hwIn).1
    have hs' := (hRegCorner (w + unit _ ν) hw').2 (not_or.mp hwIn).2
    have hAll : ¬ inside := by
      obtain ⟨a, b, hwEq⟩ := hw
      intro h
      exact (not_or.mp hwIn).1 (hwEq.symm ▸ h a b)
    obtain ⟨hMem, hBound⟩ := dataExtension_exterior_bond_comparison S hj hRM V hV hε
      hOne hTwo hsOne hsTwo hAvg (fun i k x hp h => hP j i k x hp h) hu hAxis ν w hs hs'
    have hdeq : d = d₀ := ite_eq_right hAll
    exact ⟨G.unitary _ hMem, hdeq.symm ▸ hBound⟩
  have hLocal (b : Bond (nn (hS S) S.mT S.k j)) (hb : b ∈ plaqPath i k x) :=
    dataExtension_local_oriented_data W F D hPos b (dataExtension_plaqPath_ends hCorners hb).1
      (dataExtension_plaqPath_ends hCorners hb).2
  have hDiff := dataExtension_plaquette_transfer W F i k x
    (fun b hb => (hLocal b hb).1) (fun b hb => (hLocal b hb).2) hComp
  have hLayer : PlaqIn {w : Level[S, j] | levelPoint S j w ∈ S.Ω j} i k x :=
    ⟨(hRegCorner _ hCorners.1).1, (hRegCorner _ hCorners.2.1).1,
      (hRegCorner _ hCorners.2.2.1).1, (hRegCorner _ hCorners.2.2.2).1⟩
  rw [dataExtension_lower_plaquette_is_layer S hj.le E i k x hLayer]
  refine hDiff.trans ?_
  by_cases hAll : inside
  · dsimp only [e, d]
    rw [ite_eq_left hAll, ite_eq_left hAll, mul_zero, add_zero]
    exact le_max_left _ _
  · dsimp only [e, d]
    rw [ite_eq_right hAll, ite_eq_right hAll]
    calc
      ε₁ + 4 * d₀ = (1 + 4 * (59 * Real.sqrt N) * (S.L : ℝ)^2) * ε₁ := by dsimp only [d₀]; ring
      _ ≤ bound := le_max_right _ _

/-- The lower data bound on the whole physical torus. -/
theorem dataExtension_regular_lower_data {N : ℕ} [NeZero N] {G : GaugeGroup N}
    (S : SeqDom) {j : ℕ} (hj : j < S.k) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (V : LBond (S.truncate (j + 1)) → GLN[N]) (hV : ∀ c, V c ∈ G.carrier)
    {cOne cTwo εOuter ε₁ : ℝ} (hε : 0 ≤ ε₁) (hεOuter : 0 ≤ εOuter)
    (hOne : RetainedAxialSmallness.AxialOneBlockSmallnessAt G (hS S) .mean cOne)
    (hTwo : RetainedAxialSmallness.MeanAxialSmallnessAt G (hS S) cTwo)
    (hsOne : (S.L : ℝ)^2 * ε₁ ≤ cOne) (hsTwo : (S.L : ℝ)^2 * ε₁ ≤ cTwo)
    (hAvg : ∀ (U : Config N (nn (hS S) S.mT S.k j)), LatticeKappa.IsGField G U →
      ∀ (z : Level[S, j]) (i : Fin 4),
        PlaqBoundHS U (RetainedAxialSmallness.twoBlocks z (hS S) i) ε₁ → avgM U z i (hS S) ∈ G.carrier)
    (hReg : RegularData (S.truncate (j + 1)) V εOuter)
    (hP : ∀ l i k (x : Level[S, l]), IsDataPlaquette (S.truncate (j + 1)) l i k x →
      (∃ a b, levelPoint S l (dataCorner S l i k x a b) ∈ dataExtensionBoundary S (j + 1)) →
      hs ((plaq (dataAtLevel (S.truncate (j + 1)) V l) i k x : Mat[N]) - 1) ≤ ε₁)
    (hu : ∀ x, dataExtensionGauge S j V x ∈ G.carrier)
    (hAxis : ∀ y : Level[S, j + 1], dataExtensionSelected S j y →
      ∀ p : Pts (hS S), trans ((layerConfig (S.truncate (j + 1)) V j).gauge
        (dataExtensionLevelGauge S j V)) (up (hS S) S.mT S.k j y) (hS S) p = 1) :
    RegularData (S.truncate j) (dataExtensionLowerData S j V (dataExtensionGauge S j V))
      (max εOuter ((1 + 4 * (59 * Real.sqrt N) * (S.L : ℝ)^2) * ε₁)) :=
  (regularDataOn_univ_iff _ _ _).mp (dataExtension_regular_lower_data_on S hj hRM Set.univ
    (fun _ _ _ _ _ _ => Set.mem_univ _) V hV hε hεOuter hOne hTwo hsOne hsTwo hAvg
    ((regularDataOn_univ_iff _ _ _).mpr hReg) hP hu hAxis)

/-- Lemma `lem:data-extension` restricted to a prescribed set of data plaquettes. -/
theorem retained_data_extension_on {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) : RetainedDataExtensionOnTheorem G L := by
  let h := (L - 1) / 2
  have hh : 1 ≤ h := by dsimp only [h]; omega
  obtain ⟨eGauge, heGauge, hGauge⟩ := retained_dataExtension_gauge G hGc h
  obtain ⟨eOne, heOne, hOne⟩ := RetainedAxialSmallness.retained_axial_smallness_one_block G hGc h hh
  obtain ⟨eTwo, heTwo, hTwo⟩ := RetainedAxialSmallness.retained_axial_smallness_mean G hGc h hh
  obtain ⟨eAvg, heAvg, hAvg⟩ := dataExtension_avgM_mem_on_two_blocks G hGc h
  let Cax := 59 * Real.sqrt N
  have hCax : 0 < Cax := mul_pos (by norm_num) (Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N))
  have hLR : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  let K := 6 * (L : ℝ) * (Cax * (L : ℝ)^2)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let c := min (min eGauge eAvg) (min (min eOne eTwo / (L : ℝ)^2) ((1 / 2) / (K + 1)))
  have hc : 0 < c := lt_min (lt_min heGauge heAvg)
    (lt_min (div_pos (lt_min heOne heTwo) (pow_pos hLR 2)) (div_pos (by norm_num) (by positivity)))
  refine ⟨c, Cax, 7, hc, hCax, by norm_num, ?_⟩
  intro S hSL hRM j hj upper lower Z hTopCorners V hV εOuter ε₁ hε hεc hReg hP
  have hSh : hS S = h := by simp only [hS, hSL, h]
  have hεOuter : 0 ≤ εOuter := hε.trans (hεc.trans (min_le_left _ _))
  have hε₁ : ε₁ ≤ c := hεc.trans (min_le_right _ _)
  have eGaugeSmall : ε₁ ≤ eGauge := hε₁.trans ((min_le_left _ _).trans (min_le_left _ _))
  have eAvgSmall : ε₁ ≤ eAvg := hε₁.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hAxSmall : (S.L : ℝ)^2 * ε₁ ≤ min eOne eTwo := by
    rw [hSL, mul_comm]
    exact (le_div_iff₀ (pow_pos hLR 2)).mp
      (hε₁.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsOne := hAxSmall.trans (min_le_left eOne eTwo)
  have hsTwo := hAxSmall.trans (min_le_right eOne eTwo)
  have hLoop : 6 * (S.L : ℝ) * (59 * Real.sqrt N * ((S.L : ℝ)^2 * ε₁)) ≤ 1 / 2 := by
    have hSmall := hε₁.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hBudget := (le_div_iff₀ (by positivity : 0 < K + 1)).mp hSmall
    rw [hSL]
    change 6 * (L : ℝ) * (Cax * ((L : ℝ)^2 * ε₁)) ≤ _
    calc
      _ = K * ε₁ := by dsimp only [K]; ring
      _ ≤ ε₁ * (K + 1) := by rw [mul_add, mul_one, mul_comm K ε₁]; exact le_add_of_nonneg_right hε
      _ ≤ _ := hBudget
  have hPj (i k : Fin 4) (x : Level[S, j]) (hp : IsDataPlaquette (S.truncate (j + 1)) j i k x)
      (hNear : ∃ a b, levelPoint S j (dataCorner S j i k x a b) ∈ dataExtensionBoundary S (j + 1)) :
      hs ((plaq (dataAtLevel (S.truncate (j + 1)) V j) i k x : Mat[N]) - 1) ≤ ε₁ :=
    hP j i k x hp hNear
  obtain ⟨hu, hAxis⟩ := hGauge S hSh j hj hRM V hV ε₁ hε eGaugeSmall hPj
  have hOneS : RetainedAxialSmallness.AxialOneBlockSmallnessAt G (hS S) .mean eOne := by
    rw [hSh]
    exact hOne .mean
  have hTwoS : RetainedAxialSmallness.MeanAxialSmallnessAt G (hS S) eTwo := by
    rw [hSh]
    exact hTwo
  have hAvgS (U : Config N (nn (hS S) S.mT S.k j)) (hU : LatticeKappa.IsGField G U)
      (z : Level[S, j]) (i : Fin 4)
      (hB : PlaqBoundHS U (RetainedAxialSmallness.twoBlocks z (hS S) i) ε₁) :
      avgM U z i (hS S) ∈ G.carrier := by
    let Plaquettes (s : ℕ) := PlaqBoundHS U (RetainedAxialSmallness.twoBlocks z s i) ε₁
    let AverageInGroup (s : ℕ) := avgM U z i s ∈ G.carrier
    have hB' : Plaquettes h := (congrArg Plaquettes hSh).mp hB
    exact (congrArg AverageInGroup hSh).mpr (hAvg U hU z i ε₁ hε eAvgSmall hB')
  let u := dataExtensionGauge S j V
  let W := dataExtensionLowerData S j V u
  have hW : ∀ c, W c ∈ G.carrier := dataExtensionLowerData_mem G S j V hV u hu
  have hRegW := dataExtension_regular_lower_data_on S hj hRM Z hTopCorners V hV hε hεOuter hOneS hTwoS
    hsOne hsTwo hAvgS hReg hP hu hAxis
  have hRegW' : RegularDataOn (S.truncate j) Z W (max εOuter ((1 + 4 * Cax * (L : ℝ)^2) * ε₁)) := by
    rw [← hSL]
    exact hRegW
  refine ⟨u, W, hu, hW, fun _ hx => dataExtensionGauge_coarse_fixed S hj V hx,
    fun _ hx => dataExtensionGauge_outside S hj V hx, ?_, ?_, hRegW', ?_, ?_⟩
  · intro c' hc'
    exact ⟨dataExtensionLowerBond S j c' hc', rfl, dataExtensionLowerData_old S j V u c' hc'⟩
  · intro c' hc'
    exact dataExtensionGauge_earlier_data S hj hRM V c' hc'
  · intro l i k x hp hFar
    have hOut (a b : Bool) :
        levelPoint S l (dataCorner S l i k x a b) ∉ S.Ω (j + 1) := by
      intro hz
      let q := levelPoint S l (dataCorner S l i k x a b)
      have hD : dist q q ≤ 2 * sp S.L S.k (j + 1) := by
        rw [dist_self]
        exact mul_nonneg (by norm_num) (Lattices.sp_pos S.Lpos _).le
      exact hFar a b ⟨q, hz, hD⟩
    exact dataExtension_outer_data_plaquette S hj
      ((Nat.mul_le_mul_right S.L (by decide : 2 ≤ 4)).trans hRM) V u l i k x hp hOut
  · intro c' hc'
    have h := dataExtension_last_layer_average S hj hRM V hV hε hOneS hsOne hPj hu hAxis hLoop c' hc'
    rw [hSL] at h
    refine h.trans ?_
    have hC : 0 ≤ (L : ℝ) * (Cax * (L : ℝ)^2 * ε₁) := by positivity
    calc
      25 * (L : ℝ) * (59 * Real.sqrt N * ((L : ℝ)^2 * ε₁)) =
          25 * ((L : ℝ) * (Cax * (L : ℝ)^2 * ε₁)) := by dsimp only [Cax]; ring
      _ ≤ 28 * ((L : ℝ) * (Cax * (L : ℝ)^2 * ε₁)) := mul_le_mul_of_nonneg_right (by norm_num) hC
      _ = 4 * (L : ℝ) * 7 * Cax * (L : ℝ)^2 * ε₁ := by ring

/-- Lemma `lem:data-extension` on the two adjacent retained truncations. -/
theorem retained_data_extension {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) : RetainedDataExtensionTheorem G L := by
  obtain ⟨cEx, Cax, C3, hEx, hAx, hC3, hExtend⟩ := retained_data_extension_on G hGc L hL
  refine ⟨cEx, Cax, C3, hEx, hAx, hC3, ?_⟩
  intro S hSL hRM j hj upper lower V hV εOuter ε₁ hε hεc hReg hP
  obtain ⟨u, W, hu, hW, hFix, hOff, hKeep, hEarlier, hLower, hCov, hAvg⟩ :=
    hExtend S hSL hRM j hj Set.univ (fun _ _ _ _ _ _ => Set.mem_univ _) V hV εOuter ε₁ hε hεc
      ((regularDataOn_univ_iff _ _ _).mpr hReg) hP
  exact ⟨u, W, hu, hW, hFix, hOff, hKeep, hEarlier, (regularDataOn_univ_iff _ _ _).mp hLower, hCov, hAvg⟩

end

end CoreLean.RetainedVariational
