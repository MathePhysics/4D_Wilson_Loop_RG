import CoreLean.WalkDirichletWidePlaquettes
import CoreLean.WalkTransLoc
import CoreLean.WalkDirichletBridge
import CoreLean.RegionalLevelData

/-! The block-average transports in a wide Dirichlet domain. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing LatticeKappa WalkLocal
  AverageHolo AxialReference

variable {N : ℕ}

set_option maxHeartbeats 8500000 in
-- Use the same sequence of perturbations for each direction of the averaging region.
/-- Regional level data, logarithm charts and transport bounds from
wide-domain regularity and containment of the fine averaging region. -/
theorem dirichlet_regional_average_levels_lie (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
      G.carrier ≤ G.complexified →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))}, WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U0 : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        (S.toDomSeq).RegWide G S.mM U0 α₀ (dirichletRegularSites S ΩD) →
      (∀ μ x, U0 μ x ∈ G.carrier) → (S.L : ℝ) ^ 5 * (S.L : ℝ) ^ S.mM * α₀ ≤ c →
      ∀ (A'' : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ), (∀ μ x, A'' μ x ∈ G.lieC) →
      ∀ α₁ : ℝ, 0 ≤ α₁ →
      (∀ i μ x, S.ef x ∈ S.Ω i → S.ef (x + unit _ μ) ∈ S.Ω i →
        S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD → (S.L : ℝ) ^ i * ‖A'' μ x‖ ≤ α₁) →
      α₁ * S.L < c → ∀ U : Config N (SequenceAverages.N0 S),
      (∀ μ x, S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD →
        U μ x = AverageHolo.moveC U0 A'' μ x) →
      ∀ (j : ℕ) (y : Site (SequenceAverages.N0 S)) (hlat : InLat S.L j y), j ≤ S.k →
      ∀ μ : Fin 4,
        (0 < j → ∀ z : Fin 4 → ℤ, RelativeAverage.Rg (SequenceAverages.hS S) j μ 0 z →
          let x := y + fun σ => (z σ : ZMod (SequenceAverages.N0 S))
          x ∈ (S.toDomSeq).Ω (j - 1) ∧ S.ef x ∈ ΩD) →
        let h := SequenceAverages.hS S
        let base := LevelsBridge.baseOf h S.mT S.k (c0Of S hlat) j
        let V := fun l => MultiscaleAverages.Mpow h S.mT S.k (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U l
        (∀ x : Site (SequenceAverages.N0 S), Wlev S U j y hlat x ∈ G.complexified ∧
          ∀ Z : Matrix (Fin N) (Fin N) ℂ,
            ‖Ad (Wlev S U j y hlat x) Z‖ ≤ 2 * ‖Z‖ ∧
            ‖Ad (Wlev S U j y hlat x)⁻¹ Z‖ ≤ 2 * ‖Z‖) ∧
        SFAnalytic.AveragingBoxesGood base j μ V ∧
        Nonempty {d : RelativeAverage.RegionalLevelData base j μ V ε //
          (∀ l < j, IsGField G (d.reference l)) ∧
          (∀ l < j, ∀ i x, d.relative l i x ∈ G.lieC)} := by
  classical
  haveI : NeZero N := ⟨by omega⟩
  obtain ⟨cG, CG, C₁F, hcG, hCG, hC₁F, hfl⟩ := RelativeAverage.fluct_lieC_from_data G hGc h₀ hh₀
  obtain ⟨cB, CB, hcB, hCB, hbd⟩ := RelativeAverage.block_transports_bound (N := N) G hGc h₀ hh₀
  obtain ⟨cW, hcW, hmem⟩ := RelativeAverage.block_transports_mem_Gc_region G hGc
    (GaugeGroup.lieInput_of_isClosed hGc) h₀
  obtain ⟨c₂, hc₂, hPL⟩ := RelativeAverage.plaq_levels G hGc hN
  obtain ⟨cA, hcA, hAnalyticBoxes⟩ := SFAnalytic.averagingBoxesGood_of_perturbed_levels (N := N) h₀
  choose ce hce heq using fun ρ : Fin 4 => RelativeAverage.avgM_eq_avgB G hGc h₀ ρ
  set cem := Finset.univ.inf' Finset.univ_nonempty ce
  have hce0 : 0 < cem := (Finset.lt_inf'_iff _).2 fun ρ _ => hce ρ
  have hcele : ∀ ρ, cem ≤ ce ρ := fun ρ => Finset.inf'_le _ (Finset.mem_univ ρ)
  set c₀ := min (min (min (cG / 60) (1 / (62 * (CG + 1)))) (min (min (c₂ / 60) (cem / 60)) (1 / 320)))
    (min (min (cB / (4 * C₁F + 64)) (Real.log 2 / (2 * (CB + 1) * (4 * C₁F + 4))))
      (cW / (60 + 8 * (h₀ : ℝ) * (4 * C₁F + 4)))) with hc_def
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc₀ : 0 < c₀ := lt_min (lt_min (lt_min (by positivity) (by positivity))
    (lt_min (lt_min (by positivity) (by positivity)) (by norm_num)))
    (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
  let cTransport := min c₀ (min (cA / 60) (cA / (4 * C₁F + 4)))
  let c := min cTransport (ε / (60 + (4 * C₁F + 4)))
  have hc0 : 0 < c := lt_min (lt_min hc₀ (by positivity)) (by positivity)
  have hcT : c ≤ cTransport := min_le_left _ _
  have hcc₀ : c ≤ c₀ := hcT.trans (min_le_left _ _)
  have hcA0 : c ≤ cA / 60 := hcT.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcA1 : c ≤ cA / (4 * C₁F + 4) := hcT.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεc : c * (60 + (4 * C₁F + 4)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hc1 : c ≤ cG / 60 :=
    hcc₀.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hc2 : c ≤ 1 / (62 * (CG + 1)) :=
    hcc₀.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hc3 : c ≤ c₂ / 60 :=
    hcc₀.trans ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hc4 : c ≤ cem / 60 :=
    hcc₀.trans ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hc5 : c ≤ 1 / 320 :=
    hcc₀.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hc6 : c ≤ cB / (4 * C₁F + 64) :=
    hcc₀.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hc7 : c ≤ Real.log 2 / (2 * (CB + 1) * (4 * C₁F + 4)) :=
    hcc₀.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hc8 : c * (60 + 8 * (h₀ : ℝ) * (4 * C₁F + 4)) ≤ cW :=
    (le_div_iff₀ (by positivity)).1
      (hcc₀.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨c, hc0, ?_⟩
  intro S hSL hRM hn hGG ΩD hwide U0 α₀ hα0 hreg hU0G hαs A'' hA''c α₁ hα₁ hA''v hαc U hU
    j y hlat hjk μ hRegion
  dsimp only
  by_cases hj : j = 0
  · subst j
    refine ⟨fun x => ?_, fun l hl => (Nat.not_lt_zero l hl).elim,
      ⟨⟨RelativeAverage.RegionalLevelData.zero _ μ _ ε,
        fun l hl => (Nat.not_lt_zero l hl).elim,
        fun l hl => (Nat.not_lt_zero l hl).elim⟩⟩⟩
    simp only [Wlev, RelativeAverage.WB, inv_one, Ad_one']
    exact ⟨one_mem _, fun Z => ⟨by linarith [norm_nonneg Z], by linarith [norm_nonneg Z]⟩⟩
  have hjpos : 0 < j := Nat.pos_of_ne_zero hj
  subst hSL
  let D := S.ef ⁻¹' ΩD
  set h := SequenceAverages.hS S with hhd
  have hh : 1 ≤ h := hh₀
  set base := LevelsBridge.baseOf h S.mT S.k (c0Of S hlat) j
  set Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  have hLr : Lr = S.L := Lr_hS S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLpos : (0 : ℝ) < S.L := by linarith
  have hLm : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL1
  set K : ℝ := (Lr ^ 2)⁻¹ with hK
  have hK0 : 0 ≤ K := by positivity
  have hKpow : ∀ n : ℕ, K ^ n ≤ (Lr ^ n)⁻¹ := fun n => by
    have hLr1 : (1 : ℝ) ≤ Lr ^ n := one_le_pow₀ (by rw [hLr]; exact hL1)
    rw [hK, inv_pow, ← pow_mul, mul_comm, pow_mul]
    exact inv_anti₀ (by positivity) (le_self_pow₀ hLr1 two_ne_zero)
  have hKle1 : ∀ n : ℕ, K ^ n ≤ 1 := fun n =>
    (hKpow n).trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by rw [hLr]; exact hL1)))
  set X : ℝ := (S.L : ℝ) ^ 5 * (S.L : ℝ) ^ S.mM * α₀ with hXd
  have hX0 : 0 ≤ X := by positivity
  set α : ℝ := 30 * X with hαd
  have hα : 0 ≤ α := by positivity
  have hαc2 : α ≤ c₂ := by linarith
  have h320 : 320 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM * α₀ ≤ 1 := by
    have h5 : (S.L : ℝ) ≤ (S.L : ℝ) ^ 5 := le_self_pow₀ hL1 (by norm_num)
    have : (S.L : ℝ) * (S.L : ℝ) ^ S.mM * α₀ ≤ X := by
      simp only [hXd]; gcongr
    linarith
  -- the region of the level `0` lies in `Ω_{j-1}`
  have hreg0 : ∀ x' : Fin 4 → ℤ, RelativeAverage.Rg h j μ 0 x' →
      (y + fun σ => ((x' σ : ℤ) : ZMod (SequenceAverages.N0 S))) ∈ (S.toDomSeq).Ω (j - 1) := fun x' hx' =>
    (hRegion hjpos x' hx').1
  have hret0 (z : Fin 4 → ℤ) (hz : RelativeAverage.Rg h j μ 0 z) :
      (y + fun σ => ((z σ : ℤ) : ZMod (SequenceAverages.N0 S))) ∈ D :=
    (hRegion hjpos z hz).2
  set VB := VBchain h S.mT S.k G U0
  have hVB : ∀ l, IsGField G (VB l) := VBchain_mem h S.mT S.k G hGc U0 hU0G
  -- the plaquettes of `U₀` on the region of the level `0`
  have hbase0 : ∀ μ' ν' x', Lat (Lz h) 0 x' → RelativeAverage.Rg h j μ 0 x' →
      RelativeAverage.Rg h j μ 0 (x' + Pi.single μ' 1) → RelativeAverage.Rg h j μ 0 (x' + Pi.single ν' 1) →
      RelativeAverage.Rg h j μ 0 (x' + Pi.single μ' 1 + Pi.single ν' 1) →
      hs (((plaq (VB 0) μ' ν' (img h (base 0) 0 x') : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        α * K ^ j := by
    intro μ' ν' x' _ r0 r1 r2 r3
    rw [show base 0 = y from baseOf_zero S hlat, img_zero]
    have e1 := cast_add_single1 y x' μ'
    have e2 := cast_add_single1 y x' ν'
    have e3 : (y + fun σ => ((((x' + Pi.single μ' 1 + Pi.single ν' 1 : Fin 4 → ℤ)) σ : ℤ) :
        ZMod (SequenceAverages.N0 S))) =
        (y + fun σ => ((x' σ : ℤ) : ZMod (SequenceAverages.N0 S))) + CoreLean.unit _ μ' + CoreLean.unit _ ν' := by
      rw [cast_add_single1, cast_add_single1]
    have p0 := hreg0 x' r0
    have p1 := hreg0 _ r1
    have p2 := hreg0 _ r2
    have p3 := hreg0 _ r3
    rw [e1] at p1
    rw [e2] at p2
    rw [e3] at p3
    have d0 := hret0 x' r0
    have d1 := hret0 _ r1
    have d2 := hret0 _ r2
    have d3 := hret0 _ r3
    rw [e1] at d1
    rw [e2] at d2
    rw [e3] at d3
    have hw := wide_plaquettes_retained hwide hRM hα0 h320 hreg
      μ' ν' ⟨p0, p1, p2, p3⟩
      ⟨mem_nearD_of_mem d0, mem_nearD_of_mem d1, mem_nearD_of_mem d2, mem_nearD_of_mem d3⟩
    refine hw.trans ?_
    change 30 * (S.L : ℝ) ^ 3 * (S.L : ℝ) ^ S.mM * α₀ / ((S.L : ℝ) ^ (j - 1)) ^ 2 ≤ α * K ^ j
    have hKj : K ^ j = (((S.L : ℝ) ^ j) ^ 2)⁻¹ := by
      rw [hK, hLr, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
    have hLj : (S.L : ℝ) ^ j ≤ S.L * (S.L : ℝ) ^ (j - 1) := by
      rw [← pow_succ']; exact pow_le_pow_right₀ hL1 (by omega)
    have hp1 : (0 : ℝ) < (S.L : ℝ) ^ (j - 1) := by positivity
    have hpj : (0 : ℝ) < (S.L : ℝ) ^ j := by positivity
    rw [hKj, hαd, hXd, div_le_iff₀ (by positivity)]
    have hsq : ((S.L : ℝ) ^ j) ^ 2 ≤ (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ (j - 1)) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hpj.le hLj 2
    have hB : 0 ≤ 30 * (S.L : ℝ) ^ 3 * (S.L : ℝ) ^ S.mM * α₀ := by positivity
    have := mul_le_mul_of_nonneg_left hsq hB
    field_simp
    nlinarith [this]
  have hlt : ∀ l, l < j → l < S.k := fun l hl => lt_of_lt_of_le hl hjk
  have hup : ∀ l, l < j → ∀ x', Lat (Lz h) (l + 1) x' →
      MultiscaleAverages.up h S.mT S.k l (img h (base (l + 1)) (l + 1) x') = img h (base l) l x' := fun l hl x' hx' =>
    LevelsBridge.up_img h S.mT S.k base l (hlt l hl)
      (LevelsBridge.base_up h S.mT S.k (c0Of S hlat) j l hl (hlt l hl)) x' hx'
  -- the plaquettes of the levels
  have hPLb : ∀ l, l ≤ j → ∀ μ' ν', μ' ≠ ν' → ∀ x', Lat (Lz h) l x' → RelativeAverage.Rg h j μ l x' →
      RelativeAverage.Rg h j μ l (x' + Lz h ^ l • Pi.single μ' 1) →
      RelativeAverage.Rg h j μ l (x' + Lz h ^ l • Pi.single ν' 1) →
      hs (((plaq (VB l) μ' ν' (img h (base l) l x') : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        2 * (α * K ^ (j - l)) := fun l hl μ' ν' hμν x' hx' r0 r1 r2 =>
    hPL h hh j μ (MultiscaleAverages.nn h S.mT S.k) hn base VB (fun l _ => hVB l) (BlockPaths.offP h)
      (BlockPaths.ordG h) (by simp [BlockPaths.Pts]) (fun x => BlockPaths.card_ords_pos _)
      (BlockPaths.offP_inM h) (BlockPaths.ordG_perm h) α hα hαc2 hbase0 l hl
      (fun m hm ρ x'' hx'' _ _ => by
        show avgB G (VB m) (MultiscaleAverages.up h S.mT S.k m (img h (base (m + 1)) (m + 1) x'')) ρ (2 * h + 1)
          (BlockPaths.offP h) (BlockPaths.ordG h) = _
        rw [hup m (by omega) x'' hx''])
      μ' ν' hμν x' hx' r0 r1 r2
  -- the plaquettes of the boxes
  have hbox : ∀ l, l < j → ∀ ρ x', Lat (Lz h) (l + 1) x' → RelativeAverage.Rg h j μ (l + 1) x' →
      RelativeAverage.Rg h j μ (l + 1) (x' + Lz h ^ (l + 1) • Pi.single ρ 1) →
      ∀ μ' ν' z, LatticePaths.PlaqIn (LatticePaths.boxR (img h (base l) l x') (loD h) (hiD h ρ ρ)) μ' ν' z →
        hs (((plaq (VB l) μ' ν' z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
          2 * (α * K ^ (j - l)) := by
    intro l hl ρ x' hx' q0 q1 μ' ν' z hz
    obtain ⟨x'', hx'', s0, s1, s2, rfl⟩ := RelativeAverage.box_plaq (hn l) (base l) hx' q0 q1 hz
    by_cases hμν : μ' = ν'
    · subst hμν
      rw [LatticePaths.plaq_self, Units.val_one, sub_self, show hs (0 : Matrix (Fin N) (Fin N) ℂ) = 0 from hs_zero']
      positivity
    · exact hPLb l hl.le μ' ν' hμν x'' hx'' s0 s1 s2
  have h2α : ∀ n : ℕ, 2 * (α * K ^ n) ≤ 60 * c := fun n => by
    have := mul_le_mul_of_nonneg_left (hKle1 n) hα
    nlinarith
  -- the cut-off of the complex part
  set b : ℝ := α₁ * S.L * ((S.L : ℝ) ^ j)⁻¹
  set aX : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ :=
    fun ρ z => if ‖A'' ρ z‖ ≤ b then A'' ρ z else 0
  set E : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ := fun ρ z => A'' ρ z - aX ρ z
  -- Average the actual field outside the retained region at every parameter value.
  let Ufa (a : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :
      Config N (SequenceAverages.N0 S) :=
    fun ρ z => if z ∈ D ∧ z + unit _ ρ ∈ D then AverageHolo.moveC U0 (a + E) ρ z else U ρ z
  set Wfa : (Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →
      ∀ l, Config N (MultiscaleAverages.nn h S.mT S.k l) := fun a l =>
    MultiscaleAverages.Mpow h S.mT S.k (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      (Ufa a) l
  have hE0 : ∀ ρ x', Lat (Lz h) 0 x' → RelativeAverage.Rg h j μ 0 x' →
      RelativeAverage.Rg h j μ 0 (x' + Lz h ^ 0 • Pi.single ρ 1) → E ρ (img h (base 0) 0 x') = 0 := by
    intro ρ x' _ h1 h2
    rw [show base 0 = y from baseOf_zero S hlat, img_zero]
    rw [pow_zero, one_smul] at h2
    have q1 := hreg0 x' h1
    have q2 := hreg0 _ h2
    rw [cast_add_single1] at q2
    have r1 := hret0 x' h1
    have r2 := hret0 _ h2
    rw [cast_add_single1] at r2
    have hv := hA''v (j - 1) ρ _ q1 q2 r1 r2
    have hp1 : (0 : ℝ) < (S.L : ℝ) ^ (j - 1) := by positivity
    have hb : ‖A'' ρ (y + fun σ => ((x' σ : ℤ) : ZMod (SequenceAverages.N0 S)))‖ ≤ b := by
      have hLj : (S.L : ℝ) ^ j ≤ S.L * (S.L : ℝ) ^ (j - 1) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ hL1 (by omega)
      have hpj : (0 : ℝ) < (S.L : ℝ) ^ j := by positivity
      simp only [b]
      rw [← div_eq_mul_inv, le_div_iff₀ hpj]
      calc ‖A'' ρ _‖ * (S.L : ℝ) ^ j ≤ ‖A'' ρ _‖ * (S.L * (S.L : ℝ) ^ (j - 1)) :=
            mul_le_mul_of_nonneg_left hLj (norm_nonneg _)
        _ = S.L * ((S.L : ℝ) ^ (j - 1) * ‖A'' ρ _‖) := by ring
        _ ≤ S.L * α₁ := mul_le_mul_of_nonneg_left hv hLpos.le
        _ = α₁ * S.L := by ring
    simp only [E, aX]
    rw [if_pos hb, sub_self]
  have hRetImg (ρ : Fin 4) (z : Fin 4 → ℤ) (hz : RelativeAverage.Rg h j μ 0 z)
      (hz' : RelativeAverage.Rg h j μ 0 (z + Lz h ^ 0 • Pi.single ρ 1)) :
       img h (base 0) 0 z ∈ D ∧ img h (base 0) 0 z + unit (SequenceAverages.N0 S) ρ ∈ D := by
    rw [show base 0 = y from baseOf_zero S hlat, img_zero]
    have h1 := hret0 _ hz'
    rw [pow_zero, one_smul, cast_add_single1] at h1
    exact ⟨hret0 z hz, h1⟩
  -- the fluctuations of the levels of `𝐔` relative to those of `U₀`
  set a₁ : ℕ → ℝ := fun l => (4 * C₁F + 4) * c * (Lr ^ (j - l))⁻¹ with ha₁
  set A' : ∀ l, Fin 4 → Site (MultiscaleAverages.nn h S.mT S.k l) → Matrix (Fin N) (Fin N) ℂ := fun l ν z =>
    if hz : ∃ A ∈ G.lieC, Wfa aX l ν z = expU (Complex.I • A) * VB l ν z ∧ ‖A‖ ≤ a₁ l then hz.choose else 0
    with hA'
  have haX : ∀ ρ z, aX ρ z ∈ G.lieC := fun ρ z => by
    simp only [aX]; split_ifs
    · exact hA''c ρ z
    · exact ⟨0, G.zero_mem_lie, 0, G.zero_mem_lie, by simp⟩
  have haXn : ‖aX‖ < c * (Lr ^ j)⁻¹ := by
    have hpos : (0 : ℝ) < ((S.L : ℝ) ^ j)⁻¹ := by positivity
    have hb' : b < c * (Lr ^ j)⁻¹ := by
      rw [hLr]; simp only [b]; exact mul_lt_mul_of_pos_right hαc hpos
    refine lt_of_le_of_lt ?_ hb'
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ρ => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun z => ?_
    simp only [aX]; split_ifs with hz
    · exact hz
    · rw [norm_zero]; positivity
  have hfl' : ∀ l, l ≤ j → ∀ ρ x', Lat (Lz h) l x' → RelativeAverage.Rg h j μ l x' →
      RelativeAverage.Rg h j μ l (x' + Lz h ^ l • Pi.single ρ 1) →
      Wfa aX l ρ (img h (base l) l x') = expU (Complex.I • A' l ρ (img h (base l) l x')) * VB l ρ (img h (base l) l x') ∧
        ‖A' l ρ (img h (base l) l x')‖ ≤ a₁ l ∧ A' l ρ (img h (base l) l x') ∈ G.lieC := by
    intro l hl ρ x' hx1 hx2 hx3
    have hex := hfl j μ (MultiscaleAverages.nn h S.mT S.k) hn base VB (fun a => BchainV h S.mT S.k VB a)
      (fun a => gchainV h S.mT S.k VB a) Wfa (fun l => 2 * (α * K ^ (j - l))) c (2 * α) hVB
      (fun l hl ρ x' hx' q0 q1 => ⟨hbox l hl ρ x' hx' q0 q1, by
          show avgB G (VB l) (MultiscaleAverages.up h S.mT S.k l (img h (base (l + 1)) (l + 1) x')) ρ (2 * h + 1)
            (BlockPaths.offP h) (BlockPaths.ordG h) = _
          rw [hup l hl x' hx']
          refine (heq ρ (VB l) (hVB l) (hn l) (img h (base l) l x') (2 * (α * K ^ (j - l))) (by positivity) ?_
            (hbox l hl ρ x' hx' q0 q1)).symm
          linarith [h2α (j - l), hcele ρ], fun a =>
          ⟨LevelsBridge.mpow_level h S.mT S.k _ (c0Of S hlat) j l hl (hlt l hl) ρ x' hx', by
            show RelativeAverage.relLog (VB l) (BchainV h S.mT S.k VB a l)
              (MultiscaleAverages.up h S.mT S.k l (img h (base (l + 1)) (l + 1) x')) ρ h = _
            rw [hup l hl x' hx']⟩⟩)
      (fun l hl x' hx' _ a => by
        show gchainV h S.mT S.k VB a l (MultiscaleAverages.up h S.mT S.k l (img h (base (l + 1)) (l + 1) x')) *
          RelativeAverage.siteFactor (VB l) (BchainV h S.mT S.k VB a l)
            (MultiscaleAverages.up h S.mT S.k l (img h (base (l + 1)) (l + 1) x')) h = _
        rw [hup l hl x' hx'])
      (fun _ _ => rfl)
      (fun a ρ x' hx' h1 h2 => ⟨by
           change Ufa a ρ (img h (base 0) 0 x') = AverageHolo.moveC U0 a ρ (img h (base 0) 0 x')
           simp only [Ufa, if_pos (hRetImg ρ x' h1 h2), AverageHolo.moveC, Pi.add_apply,
            hE0 ρ x' hx' h1 h2, add_zero], rfl⟩)
      (fun l _ => ⟨by positivity, by
          have := mul_le_mul_of_nonneg_left (hKpow (j - l)) hα
          nlinarith⟩)
      hc0 (by positivity) (by linarith) (by linarith)
      (by
        have h1 : CG * (2 * α + 2 * c) ≤ CG * (62 * c) := mul_le_mul_of_nonneg_left (by linarith) hCG
        have h2 : CG * (62 * c) ≤ CG * (62 * (1 / (62 * (CG + 1)))) :=
          mul_le_mul_of_nonneg_left (by linarith) hCG
        have h3 : CG * (62 * (1 / (62 * (CG + 1)))) ≤ 1 := by
          rw [show CG * (62 * (1 / (62 * (CG + 1)))) = CG / (CG + 1) by field_simp]
          rw [div_le_one (by positivity)]; linarith
        linarith)
      l hl ρ x' hx1 hx2 hx3 aX haX haXn
    have hex' : ∃ A ∈ G.lieC, Wfa aX l ρ (img h (base l) l x') = expU (Complex.I • A) * VB l ρ (img h (base l) l x') ∧
        ‖A‖ ≤ a₁ l := by
      obtain ⟨A, hA, h1, h2⟩ := hex
      exact ⟨A, hA, h1, by simp only [ha₁]; linarith⟩
    simp only [hA', dif_pos hex']
    exact ⟨hex'.choose_spec.2.1, hex'.choose_spec.2.2, hex'.choose_spec.1⟩
  have he0 : 0 ≤ (4 * C₁F + 4) * c := by positivity
  have hecB : (4 * C₁F + 4) * c ≤ cB := by
    have := mul_le_mul_of_nonneg_left hc6 (by positivity : (0 : ℝ) ≤ 4 * C₁F + 4)
    rw [mul_div_assoc'] at this
    have h64 : (4 * C₁F + 4) * cB / (4 * C₁F + 64) ≤ cB := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hCe : 2 * CB * ((4 * C₁F + 4) * c) ≤ Real.log 2 := by
    have := mul_le_mul_of_nonneg_left hc7 (by positivity : (0 : ℝ) ≤ 2 * (CB + 1) * (4 * C₁F + 4))
    have e : 2 * (CB + 1) * (4 * C₁F + 4) * (Real.log 2 / (2 * (CB + 1) * (4 * C₁F + 4))) = Real.log 2 := by
      field_simp
    rw [e] at this
    have : 2 * CB * ((4 * C₁F + 4) * c) ≤ 2 * (CB + 1) * (4 * C₁F + 4) * c := by nlinarith
    linarith
  have h60 : 60 * c ≤ cB := by
    have := mul_le_mul_of_nonneg_left hc6 (by norm_num : (0 : ℝ) ≤ 60)
    have h64 : 60 * (cB / (4 * C₁F + 64)) ≤ cB := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hA_le (l : ℕ) : a₁ l ≤ (4 * C₁F + 4) * c := by
    rw [ha₁]
    refine mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ ?_))
    rwa [hLr]
  have hUV (l : ℕ) (hl : l < j) (ν : Fin 4) (x' : Fin 4 → ℤ)
      (hx : Lat (Lz h) l x') (h0 : RelativeAverage.Rg h j μ l x')
      (h1 : RelativeAverage.Rg h j μ l (x' + Lz h ^ l • Pi.single ν 1)) :
      Wfa aX l ν (img h (base l) l x') = moveC (VB l) (A' l) ν (img h (base l) l x') :=
    (hfl' l hl.le ν x' hx h0 h1).1
  have hBox (l : ℕ) (hl : l < j) (ρ : Fin 4) (x' : Fin 4 → ℤ)
      (hx : Lat (Lz h) (l + 1) x') (h0 : RelativeAverage.Rg h j μ (l + 1) x')
      (h1 : RelativeAverage.Rg h j μ (l + 1) (x' + Lz h ^ (l + 1) • Pi.single ρ 1)) :
      let z := img h (base l) l x'
      (∀ μ' ν' w, LatticePaths.PlaqIn (LatticePaths.boxR z (loD h) (hiD h ρ ρ)) μ' ν' w →
        hs ((plaq (VB l) μ' ν' w : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ 2 * (α * K ^ (j - l))) ∧
      (∀ ν w, RelativeAverage.BoxBond z h ρ ν w → ‖A' l ν w‖ ≤ a₁ l) := by
    refine ⟨hbox l hl ρ x' hx h0 h1, fun ν w hw => ?_⟩
    obtain ⟨w', hw', r0, r1, rfl⟩ := RelativeAverage.box_site (hn l) (base l) hx h0 h1 hw
    exact (hfl' l hl.le ν w' hw' r0 r1).2.1
  have hGood := hAnalyticBoxes hn base j μ VB (Wfa aX) A' (fun l => 2 * (α * K ^ (j - l))) a₁
    (fun l => (hVB l).gauge)
    (fun l _ => ⟨by positivity, by simp only [ha₁]; positivity,
      (h2α _).trans (by linarith only [(le_div_iff₀ (by norm_num : (0 : ℝ) < 60)).mp hcA0]),
      (hA_le l).trans (by
        have h := (le_div_iff₀ (by positivity : 0 < 4 * C₁F + 4)).mp hcA1
        simpa only [mul_comm] using h)⟩) hUV hBox
  have hXE : aX + E = A'' := by funext ρ z; simp only [E, Pi.add_apply]; abel
  have hWa : Wfa aX = fun l => MultiscaleAverages.Mpow h S.mT S.k (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U l := by
    have hEq : Ufa aX = U := by
      funext ρ z
      simp only [Ufa, hXE]
      split_ifs with hz
      · exact (hU ρ z hz.1 hz.2).symm
      · rfl
    funext l
    simp only [Wfa, hEq]
  have hTransport (x : Site (SequenceAverages.N0 S)) : Wlev S U j y hlat x ∈ G.complexified ∧
      ∀ Z : Matrix (Fin N) (Fin N) ℂ, ‖Ad (Wlev S U j y hlat x) Z‖ ≤ 2 * ‖Z‖ ∧
        ‖Ad (Wlev S U j y hlat x)⁻¹ Z‖ ≤ 2 * ‖Z‖ := by
    have hW := hbd j μ (MultiscaleAverages.nn h S.mT S.k) hn base VB (Wfa aX) A' (fun l => 2 * (α * K ^ (j - l))) a₁
      ((4 * C₁F + 4) * c) hVB
      hUV hBox
      (fun l _ => ⟨by positivity, by simp only [ha₁]; positivity, by linarith [h2α (j - l)], le_rfl⟩)
      he0 hecB hCe j le_rfl 0 (fun σ => dvd_zero _) (RB_top S j μ).2.1
      ((RelativeAverage.ptEquiv h j).symm
        (fun σ => ⟨SmallFieldBlocks.psi S.toDomSeq j y x σ % (2 * h + 1) ^ j, Nat.mod_lt _ (by positivity)⟩))
    have hc8' : c * (60 + 8 * (h : ℝ) * (4 * C₁F + 4)) ≤ cW := hc8
    have hWmem := hmem j μ (MultiscaleAverages.nn h S.mT S.k) hn base VB (Wfa aX) A'
      (fun l => 2 * (α * K ^ (j - l))) a₁ hVB
      hUV hBox
      (fun l _ => by
        have ha' := mul_le_mul_of_nonneg_left (hA_le l) (by positivity : 0 ≤ 8 * (h : ℝ))
        exact ⟨by positivity, by rw [ha₁]; positivity,
          (h2α (j - l)).trans (by nlinarith only [hc8', mul_nonneg (by positivity : 0 ≤ 8 * (h : ℝ) * (4 * C₁F + 4)) hc0.le]),
          ha'.trans (by nlinarith only [hc8', hc0.le])⟩)
      (fun l hl ν x' hx1 hx2 hx3 => (hfl' l hl.le ν x' hx1 hx2 hx3).2.2) hGG
      j le_rfl 0 (fun σ => dvd_zero _) (RB_top S j μ).2.1
      ((RelativeAverage.ptEquiv h j).symm
        (fun σ => ⟨SmallFieldBlocks.psi S.toDomSeq j y x σ % (2 * h + 1) ^ j, Nat.mod_lt _ (by positivity)⟩))
    rw [hWa] at hW hWmem
    unfold Wlev
    exact ⟨hWmem, hW⟩
  rw [hWa] at hGood
  refine ⟨hTransport, hGood, ⟨⟨{
    reference := VB
    relative := A'
    curvature := fun l => 2 * (α * K ^ (j - l))
    size := a₁
    isGaugeField := fun l => (hVB l).gauge
    agrees := ?_
    boxBounds := ?_
    small := ?_ }, fun l _ => hVB l, ?_⟩⟩⟩
  · rintro l hl ν z ⟨hz, h₁, h₂⟩
    exact congrArg (fun V => V l ν (img h (base l) l z)) hWa.symm |>.trans (hUV l hl ν z hz h₁ h₂)
  · rintro l hl ρ z ⟨hz, h₁, h₂⟩
    exact hBox l hl ρ z hz h₁ h₂
  · intro l _
    rw [ha₁]
    refine ⟨by positivity, by positivity, ?_⟩
    calc
      _ ≤ 2 * (α * (Lr ^ (j - l))⁻¹) + (4 * C₁F + 4) * c * (Lr ^ (j - l))⁻¹ :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hKpow _) hα)
          (by norm_num)) le_rfl
      _ = (2 * α + (4 * C₁F + 4) * c) * (Lr ^ (j - l))⁻¹ := by ring
      _ ≤ ε * (Lr ^ (j - l))⁻¹ :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hεc, hαd, hαs]) (by positivity)

  · intro l _ i x
    change A' l i x ∈ G.lieC
    simp only [hA']
    split_ifs with hx
    · exact hx.choose_spec.1
    · exact GaugeGroup.lie_subset_lieC G.zero_mem_lie

/-- Regional level data, logarithm charts and transport bounds from
wide-domain regularity and containment of the fine averaging region. -/
theorem dirichlet_regional_average_levels (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
      G.carrier ≤ G.complexified →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))}, WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U0 : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        (S.toDomSeq).RegWide G S.mM U0 α₀ (dirichletRegularSites S ΩD) →
      (∀ μ x, U0 μ x ∈ G.carrier) → (S.L : ℝ) ^ 5 * (S.L : ℝ) ^ S.mM * α₀ ≤ c →
      ∀ (A'' : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ), (∀ μ x, A'' μ x ∈ G.lieC) →
      ∀ α₁ : ℝ, 0 ≤ α₁ →
      (∀ i μ x, S.ef x ∈ S.Ω i → S.ef (x + unit _ μ) ∈ S.Ω i →
        S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD → (S.L : ℝ) ^ i * ‖A'' μ x‖ ≤ α₁) →
      α₁ * S.L < c → ∀ U : Config N (SequenceAverages.N0 S),
      (∀ μ x, S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD →
        U μ x = AverageHolo.moveC U0 A'' μ x) →
      ∀ (j : ℕ) (y : Site (SequenceAverages.N0 S)) (hlat : InLat S.L j y), j ≤ S.k →
      ∀ μ : Fin 4,
        (0 < j → ∀ z : Fin 4 → ℤ, RelativeAverage.Rg (SequenceAverages.hS S) j μ 0 z →
          let x := y + fun σ => (z σ : ZMod (SequenceAverages.N0 S))
          x ∈ (S.toDomSeq).Ω (j - 1) ∧ S.ef x ∈ ΩD) →
        let h := SequenceAverages.hS S
        let base := LevelsBridge.baseOf h S.mT S.k (c0Of S hlat) j
        let V := fun l => MultiscaleAverages.Mpow h S.mT S.k (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U l
        (∀ x : Site (SequenceAverages.N0 S), Wlev S U j y hlat x ∈ G.complexified ∧
          ∀ Z : Matrix (Fin N) (Fin N) ℂ,
            ‖Ad (Wlev S U j y hlat x) Z‖ ≤ 2 * ‖Z‖ ∧
            ‖Ad (Wlev S U j y hlat x)⁻¹ Z‖ ≤ 2 * ‖Z‖) ∧
        SFAnalytic.AveragingBoxesGood base j μ V ∧
        Nonempty (RelativeAverage.RegionalLevelData base j μ V ε) := by
  obtain ⟨c, hc, h⟩ := dirichlet_regional_average_levels_lie h₀ hh₀ G hGc hN hε
  refine ⟨c, hc, ?_⟩
  intro S hSL hRM hn hGG ΩD hWide U0 α₀ hα₀ hReg hU0 hα A'' hA'' α₁ hα₁ hA hSmall U hU
    j y hLat hj μ hRegion
  obtain ⟨hW, hBoxes, ⟨d⟩⟩ := h S hSL hRM hn hGG hWide U0 α₀ hα₀ hReg hU0 hα
    A'' hA'' α₁ hα₁ hA hSmall U hU j y hLat hj μ hRegion
  exact ⟨hW, hBoxes, ⟨d.val⟩⟩

/-- The scalar transports and logarithm charts on the retained sequence. -/
theorem Wlev_bounds_and_boxes_good_dirichlet (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
      G.carrier ≤ G.complexified →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))}, WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U0 : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        (S.toDomSeq).RegWide G S.mM U0 α₀ (dirichletRegularSites S ΩD) →
      (∀ μ x, U0 μ x ∈ G.carrier) → (S.L : ℝ) ^ 5 * (S.L : ℝ) ^ S.mM * α₀ ≤ c →
      ∀ (A'' : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ), (∀ μ x, A'' μ x ∈ G.lieC) →
      ∀ α₁ : ℝ, 0 ≤ α₁ →
      (∀ i μ x, S.ef x ∈ S.Ω i → S.ef (x + unit _ μ) ∈ S.Ω i →
        S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD → (S.L : ℝ) ^ i * ‖A'' μ x‖ ≤ α₁) →
      α₁ * S.L < c → ∀ U : Config N (SequenceAverages.N0 S),
      (∀ μ x, S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD →
        U μ x = AverageHolo.moveC U0 A'' μ x) →
      ∀ (j : ℕ) (y : Site (SequenceAverages.N0 S)) (hlat : InLat S.L j y), j ≤ S.k → y ∈ (S.toDomSeq).Ω j →
        ∀ x : Site (SequenceAverages.N0 S), Wlev S U j y hlat x ∈ G.complexified ∧
          (∀ Z : Matrix (Fin N) (Fin N) ℂ,
            ‖Ad (Wlev S U j y hlat x) Z‖ ≤ 2 * ‖Z‖ ∧
            ‖Ad (Wlev S U j y hlat x)⁻¹ Z‖ ≤ 2 * ‖Z‖) ∧
        let h := SequenceAverages.hS S
        SFAnalytic.AveragingBoxesGood (LevelsBridge.baseOf h S.mT S.k (c0Of S hlat) j) j 0
          (fun l => MultiscaleAverages.Mpow h S.mT S.k (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U l) := by
  obtain ⟨c, hc, h⟩ := dirichlet_regional_average_levels h₀ hh₀ G hGc hN
    (ε := 1) (by norm_num)
  refine ⟨c, hc, ?_⟩
  intro S hSL hRM hn hGG ΩD hwide U0 α₀ hα0 hreg hU0G hαs A'' hA''c α₁ hα₁ hA''v hαc U hU
    j y hlat hjk hyΩ x
  have hM : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hRM₂ : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hL : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
    nlinarith
  have hRegion (hj : 0 < j) (z : Fin 4 → ℤ)
      (hz : RelativeAverage.Rg (SequenceAverages.hS S) j 0 0 z) :
      let p := y + fun σ => (z σ : ZMod (SequenceAverages.N0 S))
      p ∈ (S.toDomSeq).Ω (j - 1) ∧ S.ef p ∈ ΩD := by
    intro p
    have h1 := region_scale_gen hRM₂ hyΩ z hz
    change j ≤ S.toDomSeq.sc p + 1 at h1
    exact ⟨S.toDomSeq.Ω_anti (by omega) (S.toDomSeq.mem_sc p),
      positive_average_region_retained hwide hRM₂ hj hyΩ z hz⟩
  obtain ⟨hW, hGood, _⟩ :=
    h S hSL hRM hn hGG hwide U0 α₀ hα0 hreg hU0G hαs A'' hA''c α₁ hα₁ hA''v hαc
      U hU j y hlat hjk 0 hRegion
  exact ⟨(hW x).1, (hW x).2, hGood⟩

/-- The regional transport bounds on the retained sequence. -/
theorem Wlev_bounds_dirichlet (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
      G.carrier ≤ G.complexified →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))}, WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U0 : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        (S.toDomSeq).RegWide G S.mM U0 α₀ (dirichletRegularSites S ΩD) →
      (∀ μ x, U0 μ x ∈ G.carrier) → (S.L : ℝ) ^ 5 * (S.L : ℝ) ^ S.mM * α₀ ≤ c →
      ∀ (A'' : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ), (∀ μ x, A'' μ x ∈ G.lieC) →
      ∀ α₁ : ℝ, 0 ≤ α₁ →
      (∀ i μ x, S.ef x ∈ S.Ω i → S.ef (x + unit _ μ) ∈ S.Ω i →
        S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD → (S.L : ℝ) ^ i * ‖A'' μ x‖ ≤ α₁) →
      α₁ * S.L < c → ∀ U : Config N (SequenceAverages.N0 S),
      (∀ μ x, S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD →
        U μ x = AverageHolo.moveC U0 A'' μ x) →
      ∀ (j : ℕ) (y : Site (SequenceAverages.N0 S)) (hlat : InLat S.L j y), j ≤ S.k → y ∈ (S.toDomSeq).Ω j →
        ∀ x : Site (SequenceAverages.N0 S), Wlev S U j y hlat x ∈ G.complexified ∧
          ∀ Z : Matrix (Fin N) (Fin N) ℂ,
            ‖Ad (Wlev S U j y hlat x) Z‖ ≤ 2 * ‖Z‖ ∧
            ‖Ad (Wlev S U j y hlat x)⁻¹ Z‖ ≤ 2 * ‖Z‖ := by
  obtain ⟨c, hc, h⟩ := Wlev_bounds_and_boxes_good_dirichlet h₀ hh₀ G hGc hN
  refine ⟨c, hc, ?_⟩
  intro S hSL hRM hn hGG ΩD hwide U0 α₀ hα0 hreg hU0G hαs A'' hA''c α₁ hα₁ hA''v hαc U hU
    j y hlat hjk hyΩ x
  obtain ⟨hMem, hNorm, _⟩ := h S hSL hRM hn hGG hwide U0 α₀ hα0 hreg hU0G hαs A'' hA''c α₁
    hα₁ hA''v hαc U hU j y hlat hjk hyΩ x
  exact ⟨hMem, hNorm⟩

/-- Regional transport bounds for the global sequence and each retained walk cube. -/
theorem Wf_bounds_dirichlet (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
      G.carrier ≤ G.complexified →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))}, WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U0 : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        (S.toDomSeq).RegWide G S.mM U0 α₀ (dirichletRegularSites S ΩD) →
      (∀ μ x, U0 μ x ∈ G.carrier) → (S.L : ℝ) ^ 5 * (S.L : ℝ) ^ S.mM * α₀ ≤ c →
      ∀ (A'' : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ), (∀ μ x, A'' μ x ∈ G.lieC) →
      ∀ α₁ : ℝ, 0 ≤ α₁ →
      (∀ i μ x, S.ef x ∈ S.Ω i → S.ef (x + unit _ μ) ∈ S.Ω i →
        S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD → (S.L : ℝ) ^ i * ‖A'' μ x‖ ≤ α₁) →
      α₁ * S.L < c → ∀ U : Config N (SequenceAverages.N0 S),
      (∀ μ x, S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD →
        U μ x = AverageHolo.moveC U0 A'' μ x) →
      (∀ y ∈ detB S.toDomSeq, ∀ x : Site (SequenceAverages.N0 S), Wf S U y x ∈ G.complexified ∧
        ∀ Z : Matrix (Fin N) (Fin N) ℂ,
          ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖) ∧
      (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
          (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (hD : WalkBridge.GridDirichlet S hM hR ΩD)
          {q : (WalkBridge.toScales S hM hR).Idx}
          (hq : (WalkBridge.toDomainsDirichlet S hM hR hD).InD q),
        let T := cubeT hM hR (WalkBridge.inD_of_inDdir S hM hR hD hq) hme heM
        ∀ y ∈ detB T.toDomSeq, ∀ x : Site (SequenceAverages.N0 S), Wf T U y x ∈ G.complexified ∧
          ∀ Z : Matrix (Fin N) (Fin N) ℂ,
            ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖) := by
  obtain ⟨c, hc, h⟩ := Wlev_bounds_dirichlet h₀ hh₀ G hGc hN
  refine ⟨c, hc, ?_⟩
  intro S hSL hRM hn hGG ΩD hwide U0 α₀ hα0 hreg hU0G hαs A'' hA''c α₁ hα₁ hA''v hαc U hU
  have hW := h S hSL hRM hn hGG hwide U0 α₀ hα0 hreg hU0G hαs A'' hA''c α₁ hα₁ hA''v hαc U hU
  constructor
  · intro y hy x
    obtain ⟨hlat, hjk, -⟩ := detB_facts S hy
    have he : Wf S U y x = Wlev S U (S.toDomSeq.sc y) y hlat x := dif_pos hlat
    rw [he]
    exact hW _ y hlat hjk (S.toDomSeq.mem_sc y) x
  · intro hM hR e m' hme heM hD q hq
    dsimp only
    intro y hy x
    let hqt := WalkBridge.inD_of_inDdir S hM hR hD hq
    let T := cubeT hM hR hqt hme heM
    change y ∈ detB T.toDomSeq at hy
    obtain ⟨hlat, hjk, -⟩ := detB_facts T hy
    have hlat' : Blocks.InLat S.L (T.toDomSeq.sc y) y := hlat
    have hΩ : y ∈ S.toDomSeq.Ω (T.toDomSeq.sc y) :=
      Ωl_subset hM hR hme heM hqt (r := 0) (by norm_num) _ (T.toDomSeq.mem_sc y)
    change Wf T U y x ∈ G.complexified ∧ _
    rw [WfT_eq_Wlev hM hR hqt hme heM U hlat' x]
    exact hW _ y hlat' hjk hΩ x

end SFBounds
end CoreLean
end
