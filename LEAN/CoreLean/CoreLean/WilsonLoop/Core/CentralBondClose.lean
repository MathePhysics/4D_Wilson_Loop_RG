module

public import CoreLean.RetainedDataExtension
public import CoreLean.SupportContinuation
public import CoreLean.WilsonLoop.Core.AverageDomain
public import CoreLean.WilsonLoop.Core.BlockAverageNearOne
public import CoreLean.WilsonLoop.Core.CentralBond
public import CoreLean.WilsonLoop.Core.CentralBondAverage
public import CoreLean.WilsonLoop.Core.LayerDeviation
public import CoreLean.WilsonLoop.Core.StepCascade
public import CoreLean.WilsonLoop.Core.StepCoordinateSetting
public import CoreLean.WilsonLoop.Core.StepMoveFieldLocality
public import CoreLean.WilsonLoop.Core.UnitAverageEstimates
public import CoreLean.WilsonLoop.Lattice.BondEnds

@[expose] public section

/-!
# Two fields which are close off the central bonds and have the same averages

Core, `eq:old-tests-central` in the proof of `lem:old-tests`(i), which uses `lem:central-bond` and `prop:relative-average-order`(vi).  If two gauge fields on `T^{(n)}` are within `t` of one another
at the bonds of a union of blocks which are not central bonds, if they have the same averages at the bonds of `T^{(n+1)}` there, and if the plaquettes of one of them are small, then they are within
`K t` of one another at all the bonds of the set.

* `plaqDev_le_add_four_mul`: the plaquettes of two fields which are close are close.
* `exists_norm_sub_le_unitCentralBond`: the statement at one bond of the block lattice.
* `Scales.exists_norm_sub_le_of_stepStarBonds`: the statement on a union of blocks.
-/

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open CubeGrid BlockHolonomies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The plaquettes of two fields which are close on the bonds of the plaquette are close.** -/
theorem plaqDev_le_add_four_mul {n : ℕ} [NeZero n] {U V : GField G n} {t : ℝ} {p : Site n × Fin 4 × Fin 4}
    (h : ∀ σ w, w ∈ plaqCorners p.1 p.2.1 p.2.2 → w + unit n σ ∈ plaqCorners p.1 p.2.1 p.2.2 → ‖((U σ w : GLN) : Mat) - (V σ w : GLN)‖ ≤ t) :
    (plaqDev U p : ℝ) ≤ plaqDev V p + 4 * t := by
  obtain ⟨x, μ, ν⟩ := p
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hu : ∀ (F : GField G n) (W : GLN), W ∈ [F.toConfig μ x, F.toConfig ν (x + unit n μ), F.toConfig μ (x + unit n ν), F.toConfig ν x] →
      (W : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun F W hW => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
    rcases hW with rfl | rfl | rfl | rfl <;> exact G.unitary _ (SetLike.coe_mem _)
  have h1 := SupportCont.hs_plaq_sub_le U.toConfig V.toConfig μ ν x (hu U) (hu V)
  have hb : ∀ σ w, w ∈ plaqCorners x μ ν → w + unit n σ ∈ plaqCorners x μ ν → hs (((U.toConfig σ w : GLN) : Mat) - ((V.toConfig σ w : GLN) : Mat)) ≤ t := fun σ w a b =>
    (hs_le_opNorm hN _).trans (h σ w a b)
  have c1 : x ∈ plaqCorners x μ ν := by simp [plaqCorners]
  have c2 : x + unit n μ ∈ plaqCorners x μ ν := by simp [plaqCorners]
  have c3 : x + unit n ν ∈ plaqCorners x μ ν := by simp [plaqCorners]
  have c4 : x + unit n μ + unit n ν ∈ plaqCorners x μ ν := by simp [plaqCorners]
  have b1 := hb μ x c1 c2
  have b2 := hb ν _ c2 c4
  have b3 := hb μ _ c3 (add_right_comm x (unit n μ) (unit n ν) ▸ c4)
  have b4 := hb ν x c1 c3
  have h2 := hs_add_le (((plaq U.toConfig μ ν x : GLN) : Mat) - ((plaq V.toConfig μ ν x : GLN) : Mat)) (((plaq V.toConfig μ ν x : GLN) : Mat) - 1)
  rw [sub_add_sub_cancel] at h2
  rw [coe_plaqDev, coe_plaqDev]
  linarith only [h1, h2, b1, b2, b3, b4]

/-- The distance of the quotient of two elements of `G` from `1` is their distance. -/
theorem norm_coe_mul_inv_sub_one (X Y : G.carrier) : ‖((X * Y⁻¹ : G.carrier) : GLN).val - 1‖ = ‖((X : GLN) : Mat) - (Y : GLN)‖ := by
  rw [Subgroup.coe_mul, Subgroup.coe_inv]
  exact LatticeKappa.norm_mul_inv_sub_one'' (G.unitary _ Y.2)

variable [CompactSpace G.carrier] {r : ℝ}

/-- **Two fields which are close off the central bond of `c` and have the same average at `c`** (Core, `eq:old-tests-central`) are close at the central bond. -/
theorem exists_norm_sub_le_unitCentralBond (hr : G.IsLogRadius r) {L : ℕ} (hL : Odd L) (hL1 : 1 < L) :
    ∃ c₀ K : ℝ, 0 < c₀ ∧ 1 ≤ K ∧ ∀ {m : ℕ} [NeZero m] [NeZero (L * m)], 3 ≤ m → 2 * L + 2 ≤ L * m → ∀ (U V : GField G (L * m)) (c : Fin 4 × Site m) {t α : ℝ},
      0 ≤ t → t ≤ c₀ → 0 ≤ α → α ≤ c₀ →
      (∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → (σ, w) ≠ unitCentralBond L c → ‖((U σ w : GLN) : Mat) - (V σ w : GLN)‖ ≤ t) →
      PlaqBoundHS V.toConfig {z | blockPair L c.1 c.2 z} α →
      blockAverage G hr L U c.1 c.2 = blockAverage G hr L V c.1 c.2 →
      ‖((U c.1 (unitCentralBond L c).2 : GLN) : Mat) - (V c.1 (unitCentralBond L c).2 : GLN)‖ ≤ K * t := by
  classical
  obtain ⟨c₉, hc₉, -, Hcb⟩ := exists_centralBond (N := N) G hr hL hL1
  obtain ⟨β, hβ, Hnt⟩ := exists_isNearTrivialWith_of_plaqBoundHS G hr.pos hL
  have hr₀ := unitRadius_pos hr.pos hL.pos
  set r₀ := unitRadius r L with hr₀d
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL.pos
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  set q : ℝ := Real.sqrt N * (4 * (L : ℝ) ^ 2) with hq
  have hq0 : 0 < q := by positivity
  refine ⟨min (min β (c₉ / (5 * q))) (min (r / 1) (min (r₀ / 8) (c₉ * r₀ / 8))), max 1 (Real.pi * (L : ℝ) ^ 4 * (8 / r₀)),
    lt_min (lt_min hβ (by positivity)) (lt_min (by have := hr.pos; positivity) (lt_min (by positivity) (by positivity))), le_max_left _ _, ?_⟩
  intro m _ _ hm h2L U V c t α ht0 ht hα0 hα hUV hP havg
  have htβ := hα.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hq5 : ∀ {s : ℝ}, s ≤ min (min β (c₉ / (5 * q))) (min (r / 1) (min (r₀ / 8) (c₉ * r₀ / 8))) → s * (5 * q) ≤ c₉ := fun h =>
    (le_div_iff₀ (by positivity)).1 (h.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have htr : t ≤ r := (ht.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_eq (div_one r)
  have ht8 : t ≤ r₀ / 8 := ht.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ht9 : t ≤ c₉ * r₀ / 8 := ht.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- the field which is `U` on the two blocks, but `V` at the central bond
  set T : GField G (L * m) := fun σ w => if blockPair L c.1 c.2 w ∧ blockPair L c.1 c.2 (w + unit _ σ) ∧ (σ, w) ≠ unitCentralBond L c then U σ w else V σ w with hT
  have hTV : ∀ σ w, ‖((T σ w : GLN) : Mat) - (V σ w : GLN)‖ ≤ t := fun σ w => by
    by_cases h : blockPair L c.1 c.2 w ∧ blockPair L c.1 c.2 (w + unit _ σ) ∧ (σ, w) ≠ unitCentralBond L c
    · rw [show T σ w = U σ w from ite_eq_left h]; exact hUV σ w h.1 h.2.1 h.2.2
    · rw [show T σ w = V σ w from ite_eq_right h, sub_self, norm_zero]; exact ht0
  have hTb : T c.1 (unitCentralBond L c).2 = V c.1 (unitCentralBond L c).2 := ite_eq_right fun h => h.2.2 rfl
  -- its loops are near `1`
  have hloops : T.toConfig.AvgLoopsAt c₉ L c.1 c.2 := by
    refine T.avgLoopsAt_of_plaqBoundHS hL (α := α + 4 * t) (by positivity) ?_ c.1 c.2 fun μ ν z hz => ?_
    · have h1 := hq5 ht
      have h2 := hq5 hα
      have h3 : Real.sqrt N * (4 * (L : ℝ) ^ 2 * (α + 4 * t)) = q * α + 4 * (q * t) := by rw [hq]; ring
      linarith only [h1, h2, h3]
    · have h1 := plaqDev_le_add_four_mul (U := T) (V := V) (p := (z, μ, ν)) fun σ w _ _ => hTV σ w
      have h2 : (plaqDev V (z, μ, ν) : ℝ) ≤ α := hP μ ν z ⟨blockPair_of_mem_regB hL h2L hz.1, blockPair_of_mem_regB hL h2L hz.2.1, blockPair_of_mem_regB hL h2L hz.2.2.1, blockPair_of_mem_regB hL h2L hz.2.2.2⟩
      exact h1.trans (add_le_add_left h2 _)
  -- its average is near that of `V`
  obtain ⟨u, A, hA, -, -⟩ := Hnt h2L V.toConfig c (fun σ w _ _ => GField.isGField_toConfig _ σ w) hα0 htβ hP
  set B : Form1 N (L * m) := fun σ w => (1 / Complex.I : ℂ) • LogM (((T σ w * (V σ w)⁻¹ : G.carrier) : GLN) : Mat) with hB
  have hgr : ∀ σ w, ‖(((T σ w * (V σ w)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ t := fun σ w => (norm_coe_mul_inv_sub_one _ _).trans_le (hTV σ w)
  have hBn : ‖B‖ ≤ 2 * t := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun σ => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => ?_
    refine (hr.norm_smul_logM_le (T σ w * (V σ w)⁻¹).2 ((hgr σ w).trans htr)).trans ?_
    exact mul_le_mul (by linarith only [Real.pi_le_four]) (hgr σ w) (norm_nonneg _) (by norm_num)
  have hmove : AverageHolo.moveC V.toConfig B = T.toConfig := by
    funext σ w
    have h3 : expU (Complex.I • B σ w) = ((T σ w * (V σ w)⁻¹ : G.carrier) : GLN) := Units.ext (by
      rw [expU_val, hB, smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul, exp_LogM (((hgr σ w).trans htr).trans_lt hr.lt_one)])
    show expU (Complex.I • B σ w) * (V σ w : GLN) = (T σ w : GLN)
    rw [h3]; simp
  have hbn : blockNorm L c B ≤ 2 * t := (blockNorm_le_norm c B).trans hBn
  have hbn0 := blockNorm_nonneg (L := L) c B
  have hbr : blockNorm L c B ≤ r₀ / 4 := hbn.trans (by linarith only [ht8])
  have hm2 : 2 ≤ m := (by norm_num : 2 ≤ 3).trans hm
  have hX4 := norm_blockAverage_mul_inv_sub_one_le hr hL hm2 hA (B := B) (hbr.trans_lt (by linarith only [hr₀]))
  set X : Mat := (((AverageHolo.moveC V.toConfig B).blockAverage r L c.1 c.2 * (V.toConfig.blockAverage r L c.1 c.2)⁻¹ : GLN) : Mat) with hX
  have hlog : ‖LogM X‖ ≤ 4 / r₀ * t := by
    have h1 : LogM X = Complex.I • unitAvgLog r L V.toConfig B c.1 c.2 := by
      rw [unitAvgLog, smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul]
    rw [h1, norm_smul, Complex.norm_I, one_mul, unitAvgLog_apply_eq_add]
    have h2 := norm_unitQ_apply_le hr hL hm2 hA B
    have h3 := norm_unitC_apply_le hr hL hm2 hA hbr
    have h4 : 4 * blockNorm L c B ^ 2 / r₀ ^ 2 ≤ blockNorm L c B / r₀ := by
      rw [div_le_div_iff₀ (by positivity) hr₀]
      have h5 : blockNorm L c B * (4 * blockNorm L c B) ≤ blockNorm L c B * r₀ := mul_le_mul_of_nonneg_left (by linarith only [hbr]) hbn0
      have h6 := mul_le_mul_of_nonneg_right h5 hr₀.le
      linarith only [h6]
    have h5 : blockNorm L c B / r₀ ≤ 2 * t / r₀ := div_le_div_of_nonneg_right hbn hr₀.le
    refine (norm_add_le _ _).trans ((add_le_add h2 (h3.trans h4)).trans ?_)
    have h6 : 4 / r₀ * t = 2 * t / r₀ + 2 * t / r₀ := by ring
    linarith only [h5, h6]
  have hX1 : ‖X - 1‖ ≤ 8 / r₀ * t := by
    have h1 := RegularAverages.norm_LogM_sub_le (hX4.trans (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2))
    have h2 : ‖X - 1‖ ≤ ‖LogM X‖ + ‖LogM X - (X - 1)‖ := by
      have := norm_sub_le (LogM X) (LogM X - (X - 1)); rwa [sub_sub_cancel] at this
    have h3 : 2 * ‖X - 1‖ ^ 2 ≤ 2 * (1 / 4 * ‖X - 1‖) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX4 (norm_nonneg _)) (by norm_num)
    have h4 : 8 / r₀ * t = 2 * (4 / r₀ * t) := by ring
    linarith only [h1, h2, h3, h4, hlog]
  have hav : ‖((blockAverage G hr L U c.1 c.2 * (blockAverage G hr L T c.1 c.2)⁻¹ : G.carrier) : GLN).val - 1‖ ≤ 8 / r₀ * t := by
    rw [havg, norm_coe_mul_inv_sub_one, norm_sub_rev, ← norm_coe_mul_inv_sub_one]
    rw [hX, hmove] at hX1
    exact hX1
  have h8 : 8 / r₀ * t ≤ c₉ := by
    have h1 := mul_le_mul_of_nonneg_left ht9 (by positivity : 0 ≤ 8 / r₀)
    refine h1.trans_eq ?_
    field_simp
  have key := Hcb hm2 U T c (fun ρ z hz hne => (ite_eq_left ⟨hz.1, hz.2, hne⟩).symm) c₉ le_rfl (fun x Γ Γ' => hloops x Γ Γ') (hav.trans h8)
  rw [norm_coe_mul_inv_sub_one, hTb] at key
  refine key.trans (((mul_le_mul_of_nonneg_left hav (by positivity)).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right (le_max_right 1 (Real.pi * (L : ℝ) ^ 4 * (8 / r₀))) ht0))

/-- **Two fields which are close off the central bonds of a union of blocks and have the same averages there are close** (Core, `eq:old-tests-central`): for a union `X` of blocks of `T^{(n+1)}`. -/
theorem Scales.exists_norm_sub_le_of_stepStarBonds (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c₀ K : ℝ, 0 < c₀ ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → ∀ {n : ℕ} (hn : n + 1 ≤ S.k) {X : Finset (Site S.size)}, (S.cells (n + 1) hn).IsUnion X →
      ∀ {V V' : GField G (S.cellNum n)} {t α : ℝ}, 0 ≤ t → t ≤ c₀ → 0 ≤ α → α ≤ c₀ →
      (∀ b ∈ S.stepStarBonds n hn X, b ∈ S.bondsWithin n (Nat.le_of_succ_le hn) X → ‖((V b.1 b.2 : GLN) : Mat) - (V' b.1 b.2 : GLN)‖ ≤ t) →
      (∀ p : Site (S.cellNum n) × Fin 4 × Fin 4, DomainSeq.plaqCornerSites n (Nat.le_of_succ_le hn) p ⊆ X → (plaqDev V' p : ℝ) ≤ α) →
      (∀ c ∈ S.bondsWithin (n + 1) hn X, stepAverage S hr n hn V c.1 c.2 = stepAverage S hr n hn V' c.1 c.2) →
      ∀ b ∈ S.bondsWithin n (Nat.le_of_succ_le hn) X, ‖((V b.1 b.2 : GLN) : Mat) - (V' b.1 b.2 : GLN)‖ ≤ K * t := by
  by_cases hL : Odd L ∧ 1 < L
  swap
  · exact ⟨1, 1, one_pos, le_rfl, fun {S} hS => absurd ⟨hS ▸ S.odd_L, hS ▸ S.one_lt_L⟩ hL⟩
  obtain ⟨c₀, K, hc₀, hK, H⟩ := exists_norm_sub_le_unitCentralBond (N := N) (G := G) hr hL.1 hL.2
  refine ⟨c₀, K, hc₀, hK, ?_⟩
  intro S hSL n hn X hX V V' t α ht0 ht hα0 hα hstar hP hav b hb
  subst hSL
  by_cases hbs : b ∈ S.stepStarBonds n hn X
  · exact (hstar b hbs hb).trans (le_mul_of_one_le_left ht0 hK)
  have hbm : b ∈ S.bondsMeeting n (Nat.le_of_succ_le hn) X := mem_bondsMeeting.2 (.inl (mem_bondsWithin.1 hb).1)
  obtain ⟨c, rfl⟩ : ∃ c, S.centralBondAt n hn c = b := by
    by_contra hne
    exact hbs (mem_stepStarBonds.2 ⟨hbm, fun c _ h => hne ⟨c, h⟩⟩)
  have hc := (centralBondAt_mem_bondsWithin_iff hX).1 hb
  have e : S.L * S.cellNum (n + 1) = S.cellNum n := S.L_mul_cellNum_succ (by omega)
  have hm : 3 ≤ S.cellNum (n + 1) := S.three_le_cellNum_succ hn
  have hmem : ∀ {w : Site (S.L * S.cellNum (n + 1))}, blockPair S.L c.1 c.2 w → (S.cells n (Nat.le_of_succ_le hn)).centre (w.cast e : Site (S.cellNum n)) ∈ X := fun {w} hw => by
    have h : blockPair S.L c.1 c.2 ((w.cast e : Site (S.cellNum n)).cast e.symm) := by rwa [Site.cast_symm_cast e w]
    exact centre_mem_of_blockPair hX hc h
  have h1 : ∀ σ w, blockPair S.L c.1 c.2 w → blockPair S.L c.1 c.2 (w + unit _ σ) → (σ, w) ≠ unitCentralBond S.L c →
      ‖(((V.cast e.symm) σ w : GLN) : Mat) - ((V'.cast e.symm) σ w : GLN)‖ ≤ t := fun σ w h1 h2 hne => by
    have hw2 : (S.cells n (Nat.le_of_succ_le hn)).centre ((w.cast e : Site (S.cellNum n)) + unit (S.cellNum n) σ) ∈ X := by
      have h := hmem h2
      rwa [Site.cast_add_unit e w σ] at h
    have hns : (σ, w.cast e) ∈ S.stepStarBonds n hn X := mem_stepStarBonds.2 ⟨mem_bondsMeeting.2 (.inl (hmem h1)), fun c' _ (h : S.centralBondAt n hn c' = (σ, w.cast e)) => by
      have h4 : (unitCentralBond S.L c').1 = σ := congrArg Prod.fst h
      have h5 : (unitCentralBond S.L c').2.cast e = w.cast e := congrArg Prod.snd h
      have h3 : unitCentralBond S.L c' = (σ, w) := Prod.ext h4 (Site.cast_injective e h5)
      by_cases hcc : c' = c
      · exact hne (hcc ▸ h3.symm)
      · exact not_blockPair_unitCentralBond S.odd_L hm hcc (by rw [h3, show c'.1 = σ from h4]; exact ⟨h1, h2⟩)⟩
    have h6 := hstar (σ, w.cast e) hns (mem_bondsWithin.2 ⟨hmem h1, hw2⟩)
    rw [GField.cast_apply_eq, GField.cast_apply_eq]
    exact h6
  have h2 : PlaqBoundHS (V'.cast e.symm).toConfig {z | blockPair S.L c.1 c.2 z} α := (plaqBoundHS_cast_iff e.symm V' _ α).2 fun μ ν z hz => by
    refine hP (z, μ, ν) ?_
    simp only [DomainSeq.plaqCornerSites, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨centre_mem_of_blockPair hX hc hz.1, centre_mem_of_blockPair hX hc hz.2.1, centre_mem_of_blockPair hX hc hz.2.2.1, centre_mem_of_blockPair hX hc hz.2.2.2⟩
  have h3 := hav c hc
  unfold stepAverage at h3
  have h4 := H hm (S.two_mul_L_add_two_le hn) (V.cast e.symm) (V'.cast e.symm) c ht0 ht hα0 hα h1 h2 h3
  rw [GField.cast_apply_eq, GField.cast_apply_eq] at h4
  exact h4

end WilsonLoop

end CoreLean

end
