module

public import CoreLean.WalkTransports
public import CoreLean.SFWfReal

@[expose] public section

/-! Real averaging transports under the block-form plaquette hypothesis. -/

open Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean.SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay
  SmallFieldCoercivity PartitionUnity RegularAverages AxialStraightLattice BoxGeometry
  ConcretePairing LatticeKappa BlockHolonomies RelativeAverage

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
-- The real levels and the concrete levels agree on each block's determining regions.
/-- At a real gauge field with the scaled plaquette bounds, the block
averaging transports stay in the gauge group. -/
theorem Wf_mem_G_of_scaled_plaquettes_on (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N]
    (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ →
      2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * SequenceAverages.hS S + 4 ≤
        MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
      ∀ (U0 : Config N (SequenceAverages.N0 S)), IsGField G U0 →
      ∀ ε : ℝ, 0 ≤ ε → ε * (S.L : ℝ) ^ 2 ≤ c →
      ∀ D : Set (Site (SequenceAverages.N0 S)),
      (∀ y ∈ detB S.toDomSeq, 0 < S.toDomSeq.sc y → ∀ z : Fin 4 → ℤ,
        RelativeAverage.Rg (SequenceAverages.hS S) (S.toDomSeq.sc y) 0 0 z →
        (y + fun σ => ((z σ : ℤ) : ZMod (SequenceAverages.N0 S))) ∈ D) →
      (∀ j ≤ S.k, PlaqBoundHS U0 ((S.toDomSeq).Ω j ∩ D)
        (ε * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2)) →
      ∀ y ∈ detB S.toDomSeq, ∀ x, Wf S U0 y x ∈ G.carrier := by
  classical
  obtain ⟨cT, hcT, hT⟩ := RelativeAverage.block_transports_mem_G_region G hGc h₀ 0
  obtain ⟨c₂, hc₂, hPL⟩ := RelativeAverage.plaq_levels G hGc (NeZero.pos N)
  choose ce hce heq using fun ρ : Fin 4 => RelativeAverage.avgM_eq_avgB G hGc h₀ ρ
  let cem := Finset.univ.inf' Finset.univ_nonempty ce
  have hce0 : 0 < cem := (Finset.lt_inf'_iff _).2 fun ρ _ => hce ρ
  have hcele : ∀ ρ, cem ≤ ce ρ := fun ρ => Finset.inf'_le _ (Finset.mem_univ ρ)
  let c := min c₂ (min (cem / 2) (cT / 2))
  refine ⟨c, lt_min hc₂ (lt_min (by positivity) (by positivity)), ?_⟩
  intro S hSL hRM2 hn U0 hU0G ε hε hsmall D hD hP y hy x
  subst hSL
  set h := SequenceAverages.hS S
  have hh : 1 ≤ h := hh₀
  obtain ⟨hlat, hjk, -⟩ := detB_facts S hy
  set j := (S.toDomSeq).sc y
  by_cases hj : j = 0
  · unfold Wf
    rw [dite_eq_left hlat]
    have hzero (i : ℕ) (hi : i = 0) (hl : InLat S.L i y) :
        Wlev S U0 i y hl x ∈ G.carrier := by
      subst i
      exact G.carrier.one_mem
    exact hzero j hj hlat
  set base := LevelsBridge.baseOf h S.mT S.k (c0Of S hlat) j
  let Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  have hLr : Lr = S.L := Lr_hS S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLpos : (0 : ℝ) < S.L := by linarith
  set K := (Lr ^ 2)⁻¹ with hK
  have hKle1 (n : ℕ) : K ^ n ≤ 1 := by
    rw [hK, hLr, inv_pow, ← pow_mul]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  let α := ε * (S.L : ℝ) ^ 2
  have hα : 0 ≤ α := mul_nonneg hε (sq_nonneg _)
  have hαc2 : α ≤ c₂ := hsmall.trans (min_le_left _ _)
  -- the region of the level `0` lies in `Ω_{j-1}`
  have hreg0 : ∀ x' : Fin 4 → ℤ, RelativeAverage.Rg h j 0 0 x' →
      (y + fun σ => ((x' σ : ℤ) : ZMod (SequenceAverages.N0 S))) ∈ (S.toDomSeq).Ω (j - 1) := fun x' hx' => by
    have h1 := detB_region_scale S hRM2 hy x' hx'
    exact S.toDomSeq.Ω_anti (by omega) (S.toDomSeq.mem_sc _)
  set VB := VBchain h S.mT S.k G U0
  have hVB : ∀ l, IsGField G (VB l) := VBchain_mem h S.mT S.k G hGc U0 hU0G
  -- the plaquettes of `U₀` on the region of the level `0`
  have hbase0 : ∀ μ' ν' x', Lat (Lz h) 0 x' → RelativeAverage.Rg h j 0 0 x' →
      RelativeAverage.Rg h j 0 0 (x' + Pi.single μ' 1) → RelativeAverage.Rg h j 0 0 (x' + Pi.single ν' 1) →
      RelativeAverage.Rg h j 0 0 (x' + Pi.single μ' 1 + Pi.single ν' 1) →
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
    have d0 := hD y hy (Nat.pos_of_ne_zero hj) x' r0
    have d1 := hD y hy (Nat.pos_of_ne_zero hj) _ r1
    have d2 := hD y hy (Nat.pos_of_ne_zero hj) _ r2
    have d3 := hD y hy (Nat.pos_of_ne_zero hj) _ r3
    rw [e1] at d1
    rw [e2] at d2
    rw [e3] at d3
    have hw := hP (j - 1) (by omega) μ' ν' _ ⟨⟨p0, d0⟩, ⟨p1, d1⟩, ⟨p2, d2⟩, ⟨p3, d3⟩⟩
    change hs (((plaq (VB 0) μ' ν' _ : Matˣ) : Mat) - 1) ≤ _ at hw
    refine hw.trans ?_
    have hη := eta_pos (k := S.k) S.Lpos
    have hratio : SequenceAverages.a0 S / sp S.L S.k (j - 1) =
        ((S.L : ℝ) ^ (j - 1))⁻¹ := by
      change eta S.L S.k / ((_ : ℝ) * eta S.L S.k) = _
      field_simp [hη.ne', hLpos.ne']
    have hKj : K ^ j = (((S.L : ℝ) ^ j) ^ 2)⁻¹ := by
      rw [hK, hLr, inv_pow, ← pow_mul, mul_comm, pow_mul]
    have hj : (S.L : ℝ) ^ j ≤ (S.L : ℝ) * (S.L : ℝ) ^ (j - 1) := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hL1 (by omega)
    have hsq := pow_le_pow_left₀ (pow_nonneg hLpos.le _) hj 2
    rw [mul_pow] at hsq
    rw [hratio, hKj, ← div_eq_mul_inv α, inv_pow]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_assoc, ← div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr hsq) hε
  have hlt : ∀ l, l < j → l < S.k := fun l hl => lt_of_lt_of_le hl hjk
  have hup : ∀ l, l < j → ∀ x', Lat (Lz h) (l + 1) x' →
      MultiscaleAverages.up h S.mT S.k l (img h (base (l + 1)) (l + 1) x') = img h (base l) l x' := fun l hl x' hx' =>
    LevelsBridge.up_img h S.mT S.k base l (hlt l hl)
      (LevelsBridge.base_up h S.mT S.k (c0Of S hlat) j l hl (hlt l hl)) x' hx'
  -- the plaquettes of the levels
  have hPLb : ∀ l, l ≤ j → ∀ μ' ν', μ' ≠ ν' → ∀ x', Lat (Lz h) l x' → RelativeAverage.Rg h j 0 l x' →
      RelativeAverage.Rg h j 0 l (x' + Lz h ^ l • Pi.single μ' 1) →
      RelativeAverage.Rg h j 0 l (x' + Lz h ^ l • Pi.single ν' 1) →
      hs (((plaq (VB l) μ' ν' (img h (base l) l x') : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        2 * (α * K ^ (j - l)) := fun l hl μ' ν' hμν x' hx' r0 r1 r2 =>
    hPL h hh j 0 (MultiscaleAverages.nn h S.mT S.k) hn base VB (fun l _ => hVB l) (BlockPaths.offP h)
      (BlockPaths.ordG h) (by simp [BlockPaths.Pts]) (fun x => BlockPaths.card_ords_pos _)
      (BlockPaths.offP_inM h) (BlockPaths.ordG_perm h) α hα hαc2 hbase0 l hl
      (fun m hm ρ x'' hx'' _ _ => by
        show avgB G (VB m) (MultiscaleAverages.up h S.mT S.k m (img h (base (m + 1)) (m + 1) x'')) ρ (2 * h + 1)
          (BlockPaths.offP h) (BlockPaths.ordG h) = _
        rw [hup m (by omega) x'' hx''])
      μ' ν' hμν x' hx' r0 r1 r2
  -- the plaquettes of the boxes
  have hbox : ∀ l, l < j → ∀ ρ x', Lat (Lz h) (l + 1) x' → RelativeAverage.Rg h j 0 (l + 1) x' →
      RelativeAverage.Rg h j 0 (l + 1) (x' + Lz h ^ (l + 1) • Pi.single ρ 1) →
      ∀ μ' ν' z, LatticePaths.PlaqIn (LatticePaths.boxR (img h (base l) l x') (loD h) (hiD h ρ ρ)) μ' ν' z →
        hs (((plaq (VB l) μ' ν' z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
          2 * (α * K ^ (j - l)) := by
    intro l hl ρ x' hx' q0 q1 μ' ν' z hz
    obtain ⟨x'', hx'', s0, s1, s2, rfl⟩ := RelativeAverage.box_plaq (hn l) (base l) hx' q0 q1 hz
    by_cases hμν : μ' = ν'
    · subst hμν
      rw [LatticePaths.plaq_self, Units.val_one, sub_self, show hs (0 : Matrix (Fin N) (Fin N) ℂ) = 0 from CoreLean.SupportCont.hs_zero]
      positivity
    · exact hPLb l hl.le μ' ν' hμν x'' hx'' s0 s1 s2
  let V (l : ℕ) := MultiscaleAverages.Mpow h S.mT S.k (fun _ => True)
    (fun W => LogM (W : Mat)) U0 l
  have hCoinc : ∀ l, l ≤ j → ∀ ρ x, Lat (Lz h) l x → RelativeAverage.Rg h j 0 l x →
      RelativeAverage.Rg h j 0 l (x + Lz h ^ l • Pi.single ρ 1) →
      V l ρ (img h (base l) l x) = VB l ρ (img h (base l) l x) := by
    intro l
    induction l with
    | zero => intros; rfl
    | succ l ih =>
      intro hl ρ x hx q0 q1
      have hlj : l < j := by omega
      have hAvg : V (l + 1) ρ (img h (base (l + 1)) (l + 1) x) =
          avgM (V l) (img h (base l) l x) ρ h :=
        LevelsBridge.mpow_level h S.mT S.k U0 (c0Of S hlat) j l hlj (hlt l hlj) ρ x hx
      have hSmallL : 2 * (α * K ^ (j - l)) ≤ ce ρ := by
        have hh := mul_le_mul_of_nonneg_left (hKle1 (j - l)) hα
        have hα' : α ≤ cem / 2 := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
        linarith only [hh, hα', hcele ρ]
      have he := heq ρ (VB l) (hVB l) (hn l) (img h (base l) l x)
          (2 * (α * K ^ (j - l))) (by positivity) hSmallL
          (hbox l hlj ρ x hx q0 q1)
      rw [hAvg]
      change avgM (V l) (img h (base l) l x) ρ h =
        avgB G (VB l) (MultiscaleAverages.up h S.mT S.k l (img h (base (l + 1)) (l + 1) x))
          ρ (2 * h + 1) (BlockPaths.offP h) (BlockPaths.ordG h)
      rw [hup l hlj x hx, ← he]
      apply RelativeAverage.avgM_local (by have := hn l; omega)
      intro ν z hz hz'
      obtain ⟨x', hx', s0, s1, rfl⟩ := RelativeAverage.box_site (hn l) (base l) hx q0 q1 ⟨hz, hz'⟩
      exact ih hlj.le ν x' hx' s0 s1
  have hfin := hT j (MultiscaleAverages.nn h S.mT S.k) hn base V
    (fun l => 2 * (α * K ^ (j - l)))
    (fun l hl x' hx' q0 q1 => ⟨VB l, hVB l, fun ν z hz => by
      obtain ⟨u, hu, p0, p1, rfl⟩ := RelativeAverage.box_site (hn l) (base l) hx' q0 q1 hz
      exact (hCoinc l hl.le ν u hu p0 p1).symm, hbox l hl 0 x' hx' q0 q1⟩)
    (fun l _ => ⟨by positivity, by
      have hle := mul_le_mul_of_nonneg_left (hKle1 (j - l)) hα
      have hT' : α ≤ cT / 2 := hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith only [hle, hT']⟩)
    j le_rfl 0 (fun _ => dvd_zero _) (RB_top S j 0).2.1
    ((RelativeAverage.ptEquiv h j).symm
      (fun σ => ⟨SmallFieldBlocks.psi S.toDomSeq j y x σ % (2 * h + 1) ^ j, Nat.mod_lt _ (by positivity)⟩))
  unfold Wf
  rw [dite_eq_left hlat]
  exact hfin

/-- The same real averaging result when the plaquette bounds hold on the
whole sequence of domains. -/
theorem Wf_mem_G_of_scaled_plaquettes (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N]
    (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ →
      2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * SequenceAverages.hS S + 4 ≤
        MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
      ∀ (U0 : Config N (SequenceAverages.N0 S)), IsGField G U0 →
      ∀ ε : ℝ, 0 ≤ ε → ε * (S.L : ℝ) ^ 2 ≤ c →
      (∀ j ≤ S.k, PlaqBoundHS U0 ((S.toDomSeq).Ω j)
        (ε * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2)) →
      ∀ y ∈ detB S.toDomSeq, ∀ x, Wf S U0 y x ∈ G.carrier := by
  obtain ⟨c, hc, h⟩ := Wf_mem_G_of_scaled_plaquettes_on h₀ hh₀ G hGc
  exact ⟨c, hc, fun S hS hR hn U hU ε hε hs hP =>
    h S hS hR hn U hU ε hε hs Set.univ (fun _ _ _ _ _ => Set.mem_univ _)
      (by simpa only [Set.inter_univ] using hP)⟩

end CoreLean.SFBounds
