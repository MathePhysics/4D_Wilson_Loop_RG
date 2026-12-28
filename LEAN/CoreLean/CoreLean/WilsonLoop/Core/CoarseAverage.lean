module

public import CoreLean.WilsonLoop.Core.LayerDeviation
public import CoreLean.P3B17
public import CoreLean.P3B26b
public import CoreLean.WilsonLoop.Core.MovedTransport

/-!
# The averages of a complex configuration on the lattices of a run

Core, `def:component-weight`(v): for a complex configuration `𝐔` in the place of the background the data of the configurations of the walks is formed from
`M^{n+1}(𝐔)` and `M^n(𝐔)`. Here `Scales.cAverage` is the average `M^j(𝐔)` of a complex configuration as a configuration on `T^{(j)}`; at a gauge field with
small plaquettes on the cells of a bond it is the average there, and at `𝐔 = e^{iX}F` it is `e^{iA}` times the average of `F`, with `A ∈ 𝔤^c` of the order of `X`,
and holomorphic in `X` (`prop:relative-average-order`(i), (vi)).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open BoxGeometry AxialStraightLattice LevelsBridge MultiscaleAverages BlockPaths BlockHolonomies
  RetainedInteriorStraddling RetainedGauge GaugeGroup Lattices LatticePaths AverageHolo RegularAverages

/-- **The average `M^j(𝐔)` of a complex configuration**, on the lattice `T^{(j)}` of `S`. -/
def Scales.cAverage (S : Scales) {j : ℕ} (hj : j ≤ S.k) (V : Config N (nn S.blockRadius S.mT S.k 0)) : Config N (S.cellNum j) := fun μ y =>
  Mpow S.blockRadius S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) V j μ (y.cast (Scales.cellNum_eq_nn hj))

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The average of `e^{iX}F` at a bond** (see the module documentation). -/
theorem exists_cAverage_moved [NeZero N] (hG : G.LieInput) (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {j : ℕ} (hj : j ≤ S.k) (b : Fin 4 × Site (S.cellNum j)) {F : GField G S.size} {a : ℝ},
      0 ≤ a → a ≤ c → (∀ y ν σ, plaqCorners y ν σ ⊆ S.bondCells hj b → (plaqDev F (y, ν, σ) : ℝ) ≤ a * (S.spacing 0 / S.spacing j) ^ 2) →
      S.cAverage hj (F.cast S.size_eq_nn).toConfig b.1 b.2 = fieldAverage S hr j hj F b.1 b.2 ∧
      ∀ X : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat, (∀ ρ z, X ρ z ∈ G.lieC) → ∀ t : ℝ, 0 < t → t ≤ c → ‖X‖ < t * ((S.L : ℝ) ^ j)⁻¹ →
        (∃ A ∈ G.lieC, S.cAverage hj (moveC (F.cast S.size_eq_nn).toConfig X) b.1 b.2 =
          expU (Complex.I • A) * (fieldAverage S hr j hj F b.1 b.2 : GLN) ∧ ‖A‖ ≤ K * t) ∧
        AnalyticAt ℂ (fun X' => ((S.cAverage hj (moveC (F.cast S.size_eq_nn).toConfig X') b.1 b.2 : GLN) : Mat)) X := by
  by_cases hL : 3 ≤ L ∧ Odd L
  swap
  · exact ⟨1, 1, one_pos, one_pos, fun {S} hS => absurd ⟨hS ▸ S.three_le_L, hS ▸ S.odd_L⟩ hL⟩
  obtain ⟨hL3, h, hh⟩ := hL
  obtain ⟨c₁, K, hc₁, hK, H₁⟩ := RetainedRegionalRegularAverages.levels_moved_deviation_lieC G G.isClosed_mats h (by omega)
  obtain ⟨c₂, hc₂, H₂⟩ := RetainedRegionalRegularAverages.levels_QGood1 G G.isClosed_mats h (by omega)
  refine ⟨min (min c₁ c₂) (regAvgSmallConst G r L), K + 1, lt_min (lt_min hc₁ hc₂) (regAvgSmallConst_pos G hr.pos (by omega)), by positivity, ?_⟩
  rintro S hSL hmT j hj ⟨μ, y⟩ F a ha hac hP
  have hSh : S.blockRadius = h := by have := S.L_eq_two_mul_blockRadius_add_one; omega
  subst hSh
  subst hSL
  have hLz : Lz S.blockRadius = S.L := by rw [S.L_eq_two_mul_blockRadius_add_one, Lz]; push_cast; ring
  have hLr : ((2 * S.blockRadius + 1 : ℕ) : ℝ) = S.L := by rw [S.L_eq_two_mul_blockRadius_add_one]
  have ha₁ := hac.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ha₂ := hac.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ha₃ := hac.trans (min_le_right _ _)
  have hWu := S.isUnion_bondCells hj (μ, y)
  have hL2 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have hdom : F ∈ fineAvgDomainOn S hr (S.bondCells hj (μ, y)) j hj := by
    refine mem_fineAvgDomainOn_of_plaqDev_le_of_cells S hr hj hWu ha ha₃ fun w ν σ hw => (hP w ν σ hw).trans ?_
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · exact le_rfl
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel, ← S.spacing_zero_div_succ_sq_mul m, ← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hL2
  set U : Config N (nn S.blockRadius S.mT S.k 0) := (F.cast S.size_eq_nn).toConfig with hU
  have hbase : S.cAverage hj U μ y = fieldAverage S hr j hj F μ y :=
    (fieldAverage_apply_eq_Mpow_LogM_of_mem_bondCells S hr hj (μ, y) hdom).symm
  refine ⟨hbase, fun X hX t ht htc hXn => ?_⟩
  -- the region of the bond consists of the points of the two cells
  set z : Fin 4 → ℤ := fun σ => ((y σ).val : ℤ) with hz
  have hzy : ∀ σ, ((z σ : ℤ) : ZMod (S.cellNum j)) = y σ := fun σ => by simp [hz]
  have hreg₀ : ∀ w : Site S.size, w.cast S.size_eq_nn ∈ Reg S.blockRadius j μ 0 (baseOf S.blockRadius S.mT S.k z j 0) →
      w ∈ S.bondCells hj (μ, y) := fun w hw => by
    have h1 := CubeGrid.cubeOf_of_mem_Reg ((S.cells j hj).cast S.size_eq_nn) (by rw [hLz]; exact Nat.cast_pow _ _) (Nat.zero_le j) y hzy hw
    rw [CubeGrid.cubeOf_cast_cast] at h1
    exact Scales.mem_bondCells.2 h1
  have hplaq : PlaqBoundHS U (Reg S.blockRadius j μ 0 (baseOf S.blockRadius S.mT S.k z j 0))
      (a * ((((2 * S.blockRadius + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ j) := by
    rw [hU, plaqBoundHS_cast_iff, ← S.L_eq_two_mul_blockRadius_add_one, inv_pow,
      ← eq_inv_of_mul_eq_one_left (S.spacing_zero_div_sq_mul_pow j)]
    exact fun ν σ w hw => hP w ν σ (plaqIn_coe_iff.1 ⟨hreg₀ _ hw.1, hreg₀ _ hw.2.1, hreg₀ _ hw.2.2.1, hreg₀ _ hw.2.2.2⟩)
  have hlat : ∀ v : Fin 4 → ℤ, Lat (Lz S.blockRadius) 0 v := fun v σ => by rw [pow_zero]; exact one_dvd _
  have hin : ∀ v, RelativeAverage.Rg S.blockRadius j μ 0 v → img S.blockRadius (baseOf S.blockRadius S.mT S.k z j 0) 0 v ∈
      Reg S.blockRadius j μ 0 (baseOf S.blockRadius S.mT S.k z j 0) := fun v hv =>
    ⟨v, hlat v, (RetainedAxialStraight.region_iff (Nat.zero_le j) (hlat v)).1 hv, rfl⟩
  have hsh : ∀ (v : Fin 4 → ℤ) (σ : Fin 4), img S.blockRadius (baseOf S.blockRadius S.mT S.k z j 0) 0 (v + Pi.single σ 1) =
      img S.blockRadius (baseOf S.blockRadius S.mT S.k z j 0) 0 v + unit _ σ := fun v σ => by
    simpa only [pow_zero, one_smul] using (RegularAverages.img_unit (baseOf S.blockRadius S.mT S.k z j 0) (hlat v) σ).symm
  have hPl : ∀ ν' κ x, Lat (Lz S.blockRadius) 0 x → RelativeAverage.Rg S.blockRadius j μ 0 x → RelativeAverage.Rg S.blockRadius j μ 0 (x + Pi.single ν' 1) →
      RelativeAverage.Rg S.blockRadius j μ 0 (x + Pi.single κ 1) → RelativeAverage.Rg S.blockRadius j μ 0 (x + Pi.single ν' 1 + Pi.single κ 1) →
      hs (((plaq U ν' κ (img S.blockRadius (baseOf S.blockRadius S.mT S.k z j 0) 0 x) : GLN) : Mat) - 1) ≤
        a * ((((2 * S.blockRadius + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ j := fun ν' κ x _ h0 h1 h2 h3 =>
    hplaq ν' κ _ ⟨hin x h0, hsh x ν' ▸ hin _ h1, hsh x κ ▸ hin _ h2, by rw [← hsh x ν', ← hsh]; exact hin _ h3⟩
  have hSize : ∀ l, 4 * S.blockRadius + 4 ≤ nn S.blockRadius S.mT S.k l := fun l => by
    have h1 : S.L ^ 2 ≤ S.L ^ (S.mT + (S.k - l)) := Nat.pow_le_pow_right S.L_pos (by omega)
    have h2 := Nat.mul_le_mul_right S.L hL3
    rw [nn, ← S.L_eq_two_mul_blockRadius_add_one]
    rw [pow_two] at h1
    omega
  have hUG : LatticeKappa.IsGField G U := fun ρ x => (F.cast S.size_eq_nn ρ x).2
  have hTop : baseOf S.blockRadius S.mT S.k z j j = y.cast (Scales.cellNum_eq_nn hj) := by
    funext σ
    rw [Site.cast_eq_natCast_val]
    simp [baseOf, hz]
  have ht₁ := htc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht₂ := htc.trans ((min_le_left _ _).trans (min_le_right _ _))
  rw [← hLr] at hXn
  refine ⟨?_, ?_⟩
  · obtain ⟨A, hA, h1, h2⟩ := H₁ S.mT S.k j μ hj hSize z U X a t hUG ha ht ha₁ ht₁ hPl hX hXn
    rw [hTop] at h1
    refine ⟨A, hA, h1.trans ?_, h2.trans (mul_le_mul_of_nonneg_right (by linarith only) ht.le)⟩
    rw [← hbase]
    rfl
  · have h1 := H₂ S.mT S.k j μ hj hSize z U X a t hUG ha ht ha₂ ht₂ hPl hX hXn
    rw [hTop] at h1
    exact SFAnalytic.Mpow_analyticAt (fun X' => moveC U X') (fun ν w => RelativeAverage.moveC_analyticAt U X ν w) hSize j hj μ _ h1

/-- **The mean transport of the averages of `e^{iX}F`** in the two blocks of a bond of `T^{(n+1)}`: at `F` it is the transport of the mean rule, and at `e^{iX}F` it
lies in `G^c`, differs from it by a term of the order of `X`, and is holomorphic in `X` (`lem:moved-transports`(ii), (iii)). -/
theorem exists_meanTrans_moved [NeZero N] (hG : G.LieInput) (hcx : G.carrier ≤ G.complexified) (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {n : ℕ} (hn : n + 1 ≤ S.k) (b : Fin 4 × Site (S.cellNum (n + 1))) {F : GField G S.size}
      {a : ℝ}, 0 ≤ a → a ≤ c → (∀ y ν σ, plaqCorners y ν σ ⊆ S.bondCells hn b → (plaqDev F (y, ν, σ) : ℝ) ≤ a * (S.spacing 0 / S.spacing n) ^ 2) →
      ∀ z : Site (S.cellNum n), (CubeGrid.parent (S.cells n (Nat.le_of_succ_le hn)) (S.cells (n + 1) hn) z = b.2 ∨
        CubeGrid.parent (S.cells n (Nat.le_of_succ_le hn)) (S.cells (n + 1) hn) z = b.2 + unit _ b.1) →
      S.meanTrans hn (S.cAverage (Nat.le_of_succ_le hn) (F.cast S.size_eq_nn).toConfig) z =
        ((TransportRule.mean S hr hG).transport n hn (fieldAverage S hr n (Nat.le_of_succ_le hn) F) z : GLN) ∧
      ∀ X : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat, (∀ ρ z, X ρ z ∈ G.lieC) → ∀ t : ℝ, 0 < t → t ≤ c → ‖X‖ < t * ((S.L : ℝ) ^ n)⁻¹ →
        S.meanTrans hn (S.cAverage (Nat.le_of_succ_le hn) (moveC (F.cast S.size_eq_nn).toConfig X)) z ∈ G.complexified ∧
        ‖((S.meanTrans hn (S.cAverage (Nat.le_of_succ_le hn) (moveC (F.cast S.size_eq_nn).toConfig X)) z : GLN) : Mat) -
          ((TransportRule.mean S hr hG).transport n hn (fieldAverage S hr n (Nat.le_of_succ_le hn) F) z : GLN)‖ ≤ K * t ∧
        AnalyticAt ℂ (fun X' => ((S.meanTrans hn (S.cAverage (Nat.le_of_succ_le hn) (moveC (F.cast S.size_eq_nn).toConfig X')) z : GLN) : Mat)) X := by
  by_cases hL : 3 ≤ L ∧ Odd L
  swap
  · exact ⟨1, 1, one_pos, one_pos, fun {S} hS => absurd ⟨hS ▸ S.three_le_L, hS ▸ S.odd_L⟩ hL⟩
  obtain ⟨hL3, hLo⟩ := hL
  obtain ⟨c₁, K₁, hc₁, hK₁, H₁⟩ := exists_cAverage_moved (N := N) hG hr L
  choose c₂ C₂ hc₂ hC₂ H₂ using fun μ : Fin 4 => RelativeAverage.exists_trans_moveC G G.isClosed_mats hG hcx ((L - 1) / 2) μ
  set c₃ : ℝ := Finset.univ.inf' Finset.univ_nonempty c₂ with hc₃
  set C₃ : ℝ := Finset.univ.sup' Finset.univ_nonempty C₂ with hC₃
  have hc₃0 : 0 < c₃ := (Finset.lt_inf'_iff _).2 fun μ _ => hc₂ μ
  have hc₃l : ∀ μ, c₃ ≤ c₂ μ := fun μ => Finset.inf'_le _ (Finset.mem_univ μ)
  have hC₃l : ∀ μ, C₂ μ ≤ C₃ := fun μ => Finset.le_sup' _ (Finset.mem_univ μ)
  have hC₃0 : 0 < C₃ := (hC₂ 0).trans_le (hC₃l 0)
  have hrm := meanRadiusOf_pos hr.pos
  set D : ℝ := Real.sqrt N * (6 * (((L - 1) / 2 : ℕ) : ℝ) ^ 2 * 2) + 1 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨min (min c₁ (c₃ / (2 * K₁))) (min (min (c₃ / 2) (regAvgSmallConst G r L)) (meanRadiusOf r / D)), C₃ * K₁,
    lt_min (lt_min hc₁ (by positivity)) (lt_min (lt_min (by positivity) (regAvgSmallConst_pos G hr.pos (by omega))) (by positivity)), by positivity, ?_⟩
  rintro S hSL hmT n hn ⟨μ, y₁⟩ F a ha hac hP z hz
  subst hSL
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have ha₁ := hac.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ha₂ := hac.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have ha₃ := hac.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have ha₄ := hac.trans ((min_le_right _ _).trans (min_le_right _ _))
  set W := S.bondCells hn (μ, y₁) with hW
  have hWu : (S.cells n hnk).IsUnion W := (S.isUnion_bondCells hn (μ, y₁)).of_dvd (S.cells_side_dvd_cells hnk hn n.le_succ)
  set V : GField G (S.cellNum n) := fieldAverage S hr n hnk F with hV
  -- the bonds in the two blocks
  have hcell : ∀ (ρ : Fin 4) (w : Site (S.cellNum n)), (S.cells n hnk).centre w ∈ W → (S.cells n hnk).centre (w + unit _ ρ) ∈ W → S.bondCells hnk (ρ, w) ⊆ W :=
    fun ρ w h1 h2 x hx => by
      rw [hWu.mem_iff_centre x]
      rcases Scales.mem_bondCells.1 hx with h | h <;> rw [h]
      · exact h1
      · exact h2
  have hav := fun (ρ : Fin 4) (w : Site (S.cellNum n)) (h1 : (S.cells n hnk).centre w ∈ W) (h2 : (S.cells n hnk).centre (w + unit _ ρ) ∈ W) =>
    H₁ rfl hmT hnk (ρ, w) (F := F) ha ha₁ fun y ν σ h => hP y ν σ (h.trans (hcell ρ w h1 h2))
  have hpW : ∀ w : Site (S.cellNum n), CubeGrid.parent (S.cells n hnk) (S.cells (n + 1) hn) w = CubeGrid.parent (S.cells n hnk) (S.cells (n + 1) hn) z →
      (S.cells n hnk).centre w ∈ W := fun w hw => by
    rw [hW, Scales.mem_bondCells, CubeGrid.cubeOf_centre_eq_parent (S.cells_side_dvd_cells hnk hn n.le_succ) w, hw]
    exact hz
  -- the plaquettes of `V` in the box of the bond
  have e : S.L * S.cellNum (n + 1) = S.cellNum n := S.L_mul_cellNum_succ (by omega)
  set y₀ : Site (S.cellNum n) := (scaleSite S.L y₁).cast e with hy₀
  have hh2 : S.L / 2 = (S.L - 1) / 2 := by obtain ⟨m, hm⟩ := hLo; omega
  have hh3 : 2 * ((S.L - 1) / 2) + 1 = S.L := by obtain ⟨m, hm⟩ := hLo; omega
  have hn2 : 2 * S.L + 2 ≤ S.L * S.cellNum (n + 1) := S.two_mul_L_add_two_le hn
  have hbox : boxR y₀ (loD ((S.L - 1) / 2)) (hiD ((S.L - 1) / 2) μ μ) ⊆ Site.cast e.symm ⁻¹' {w | blockPair S.L μ y₁ w} := by
    rintro _ ⟨m, hm, rfl⟩
    show blockPair S.L μ y₁ _
    rw [hy₀, ← Site.cast_ofs, Site.cast_cast, Site.cast_rfl]
    unfold blockPair
    rw [hh2]
    by_cases h1 : m μ ≤ (((S.L - 1) / 2 : ℕ) : ℤ)
    · refine Or.inl (AxialReference.bm_ofs (by omega) fun σ => ?_)
      have h2 := hm σ
      simp only [loD, hiD, or_self] at h2
      by_cases hσ : σ = μ
      · subst hσ; exact ⟨h2.1, h1⟩
      · rw [ite_eq_right hσ] at h2; exact h2
    · refine Or.inr (AxialReference.bp_ofs (by omega) fun σ => ⟨fun hσ => ?_, fun hσ => ?_⟩)
      · have h2 := hm σ
        simp only [loD, hiD, or_self] at h2
        rw [ite_eq_right hσ] at h2; exact h2
      · subst hσ
        have h2 := hm σ
        simp only [loD, hiD, or_self, if_true] at h2
        constructor <;> omega
  have hVP₀ := S.plaqBoundHS_fieldAverage_blockPair_of_cells hr hn ha ha₃ hP
  have hVP := (plaqBoundHS_cast_iff _ _ _ _).1 hVP₀
  have hn4 : 4 * ((S.L - 1) / 2) + 4 ≤ S.cellNum n := by rw [← e]; omega
  have hVG : LatticeKappa.IsGField G V.toConfig := fun ρ x => (V ρ x).2
  have hsc : scaleSite S.L (y₁ + unit (S.cellNum (n + 1)) μ) = ofs (scaleSite S.L y₁) (Pi.single μ (S.L : ℤ)) := scaleSite_add_unit S.L y₁ μ
  obtain ⟨β, hβ⟩ : ∃ β : Bool, S.blockCentre n hn z = ofs y₀ (RelativeAverage.endW ((S.L - 1) / 2) μ β) := by
    rw [S.blockCentre_eq_cast_scaleSite hn z]
    rcases hz with h | h
    · exact ⟨false, by rw [h]; exact (LatticePaths.ofs_zero _).symm⟩
    · refine ⟨true, ?_⟩
      rw [h]
      refine (congrArg (Site.cast e) hsc).trans ((Site.cast_ofs e _ _).trans ?_)
      show _ = ofs y₀ (Pi.single μ ((2 * ((S.L - 1) / 2) + 1 : ℕ) : ℤ))
      rw [hh3]
  have hmove : ∀ A : Fin 4 → Site (S.cellNum n) → Mat, (∀ ρ w, A ρ w ∈ G.lieC) → ‖A‖ < c₃ → _ := fun A hA hAn =>
    H₂ μ V.toConfig hVG hn4 y₀ (fun μ' ν' w hw => (hVP μ' ν' w ⟨hbox hw.1, hbox hw.2.1, hbox hw.2.2.1, hbox hw.2.2.2⟩).trans
      (by linarith only [ha₂, hc₃l μ])) A hA (hAn.trans_le (hc₃l μ)) β _ hβ
  -- the transport at `F`
  have hmd : S.MeanDomain hn (meanRadiusOf r) V.toConfig z := by
    refine S.meanDomain_of_plaqBoundHS hn hVG.gauge (hVP.mono ?_ le_rfl) (by positivity) ?_ ((meanRadiusOf_le_inv_1024 r).trans (by norm_num))
    · rintro _ ⟨v, hv, rfl⟩
      show blockPair S.L μ y₁ _
      rw [S.blockCentre_eq_cast_scaleSite hn z, ← Site.cast_ofs, Site.cast_cast, Site.cast_rfl]
      refine blockPair_of_mem_regB hLo hn2 ?_
      rw [hh2]
      rcases hz with h | h <;> rw [h]
      · exact Or.inl ⟨v, hv, rfl⟩
      · exact Or.inr ⟨v, hv, congrArg (fun q => ofs q v) hsc⟩
    · have h1 := (le_div_iff₀ hD0).1 ha₄
      have h2 : Real.sqrt N * (6 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 * (2 * a)) = a * (D - 1) := by rw [hD]; ring
      rw [h2]
      linarith only [h1, ha]
  have hFz : S.meanTrans hn V.toConfig z = ((TransportRule.mean S hr hG).transport n hn V z : GLN) := (TransportRule.mean_transport_of_meanDomain hr hG hn hmd).symm
  refine ⟨(S.meanTrans_congr hn ((S.eqOnBlock_iff hn).2 fun ρ w h1 h2 => (hav ρ w (hpW w h1) (hpW _ h2)).1)).trans hFz, fun X hX t ht htc hXn => ?_⟩
  have ht₁ := htc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht₂ := htc.trans ((min_le_left _ _).trans (min_le_right _ _))
  -- the form of the move of the average
  classical
  set P : Fin 4 → Site (S.cellNum n) → Prop := fun ρ w => (S.cells n hnk).centre w ∈ W ∧ (S.cells n hnk).centre (w + unit _ ρ) ∈ W with hPdef
  have hex := fun ρ w (h : P ρ w) => ((hav ρ w h.1 h.2).2 X hX t ht ht₁ hXn).1
  set A : Fin 4 → Site (S.cellNum n) → Mat := fun ρ w => if h : P ρ w then (hex ρ w h).choose else 0 with hA
  have hAv : ∀ ρ w, P ρ w → S.cAverage hnk (moveC (F.cast S.size_eq_nn).toConfig X) ρ w = moveC V.toConfig A ρ w := fun ρ w h => by
    have h1 : A ρ w = (hex ρ w h).choose := dite_eq_left h
    show _ = expU (Complex.I • A ρ w) * _
    rw [h1]
    exact (hex ρ w h).choose_spec.2.1
  have hAl : ∀ ρ w, A ρ w ∈ G.lieC := fun ρ w => by
    by_cases h : P ρ w
    · rw [show A ρ w = (hex ρ w h).choose from dite_eq_left h]; exact (hex ρ w h).choose_spec.1
    · rw [show A ρ w = 0 from dite_eq_right h]; exact (GaugeGroup.lieCSubmodule hG).zero_mem
  have hAn : ‖A‖ ≤ K₁ * t := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ρ => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => by
    by_cases h : P ρ w
    · rw [show A ρ w = (hex ρ w h).choose from dite_eq_left h]; exact (hex ρ w h).choose_spec.2.2
    · rw [show A ρ w = 0 from dite_eq_right h, norm_zero]; positivity
  have hAc : ‖A‖ < c₃ := by
    have h1 := mul_le_mul_of_nonneg_left ht₂ hK₁.le
    have h2 : K₁ * (c₃ / (2 * K₁)) = c₃ / 2 := by field_simp
    linarith only [hAn, h1, h2, hc₃0]
  obtain ⟨hgood, hval⟩ := hmove A hAl hAc
  have hblk : S.EqOnBlock hn z (S.cAverage hnk (moveC (F.cast S.size_eq_nn).toConfig X)) (moveC V.toConfig A) :=
    (S.eqOnBlock_iff hn).2 fun ρ w h1 h2 => hAv ρ w ⟨hpW w h1, hpW _ h2⟩
  have hval' := hval (S.blockPt hn z)
  refine ⟨?_, ?_, ?_⟩
  · rw [S.meanTrans_congr hn hblk]
    exact hval'.1
  · rw [S.meanTrans_congr hn hblk, ← hFz]
    refine hval'.2.trans ((mul_le_mul (hC₃l μ) hAn (norm_nonneg _) hC₃0.le).trans_eq (mul_assoc _ _ _).symm)
  · set Vf : (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Config N (S.cellNum n) := fun X' ρ w =>
      if P ρ w then S.cAverage hnk (moveC (F.cast S.size_eq_nn).toConfig X') ρ w else 1 with hVf
    have hVfa : ∀ ρ w, AnalyticAt ℂ (fun X' => ((Vf X' ρ w : GLN) : Mat)) X := fun ρ w => by
      by_cases h : P ρ w
      · simp only [hVf, ite_eq_left h]
        exact ((hav ρ w h.1 h.2).2 X hX t ht ht₁ hXn).2
      · simp only [hVf, ite_eq_right h]
        exact analyticAt_const
    have hVfb : ∀ X', S.EqOnBlock hn z (S.cAverage hnk (moveC (F.cast S.size_eq_nn).toConfig X')) (Vf X') := fun X' =>
      (S.eqOnBlock_iff hn).2 fun ρ w h1 h2 => (ite_eq_left (show P ρ w from ⟨hpW w h1, hpW _ h2⟩)).symm
    have hhol : ∀ x Γ, RelativeAverage.holG (Vf X) (S.blockCentre n hn z) ((S.L - 1) / 2) x Γ =
        RelativeAverage.holG (moveC V.toConfig A) (S.blockCentre n hn z) ((S.L - 1) / 2) x Γ := fun x => congrFun (
      S.holG_blockCentre_congr hn (((S.eqOnBlock_iff hn).2 fun ρ w h1 h2 => ((S.eqOnBlock_iff hn).1 (hVfb X) ρ w h1 h2).symm.trans
        ((S.eqOnBlock_iff hn).1 hblk ρ w h1 h2))) x)
    have h1 := RelativeAverage.trans_analyticAt Vf hVfa (S.blockCentre n hn z) ((S.L - 1) / 2) (S.blockPt hn z)
      (fun i => by rw [hhol, hhol]; exact hgood.1 _ i) (by
        have h2 : RelativeAverage.expsG (Vf X) (S.blockCentre n hn z) ((S.L - 1) / 2) (S.blockPt hn z) =
            RelativeAverage.expsG (moveC V.toConfig A) (S.blockCentre n hn z) ((S.L - 1) / 2) (S.blockPt hn z) := by
          funext i
          simp only [RelativeAverage.expsG, hhol]
        rw [h2]
        exact (hgood.2 _).trans (by norm_num))
    refine h1.congr (Filter.Eventually.of_forall fun X' => ?_)
    exact congrArg (fun g : GLN => (g : Mat)) (S.meanTrans_congr hn (hVfb X')).symm

end WilsonLoop

end CoreLean

end
