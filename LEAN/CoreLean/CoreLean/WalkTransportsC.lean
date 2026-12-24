/-
`lem:block-average-transports` of BALABAN_CORE.tex, the bounds, for the blocks of every scale `j` at the points of
`Ω_j` (not only the blocks of the points of `𝐁`), at `𝐔 = e^{iA''}U₀`, `U₀` regular on the whole wide class. These are
the blocks of the local sequences of the cubes of the walks: their scales are at most those of the given sequence
(`sc_cube_le`), and their transports `W_j` depend on the sequence only through the scale (`Wf_local_eq`).

* `region_scale_gen`: the region of the level `0` of a point of `Ω_j` lies in `Ω_{j-1}`;
* `Wlev_bounds_wide`.
-/
module

public import CoreLean.WalkTransportsB

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing LatticeKappa

variable {N : ℕ}

/-- Every site in the level-zero averaging region is within two spacings of its centre. -/
theorem region_dinf_le_two_scale (S : SeqDom) {j : ℕ} (y : Site (SequenceAverages.N0 S))
    {μ : Fin 4} (x : Fin 4 → ℤ) (hx : RelativeAverage.Rg (SequenceAverages.hS S) j μ 0 x) :
    dinf (y + fun σ => ((x σ : ℤ) : ZMod (SequenceAverages.N0 S))) y ≤ 2 * S.L ^ j := by
  unfold dinf
  refine Finset.sup_le fun ν _ => ?_
  rw [Pi.add_apply, add_sub_cancel_left]
  refine (cd_intCast_le (x ν)).trans ?_
  have h1 := hx ν
  rw [Hw_zero, Lz_hS] at h1
  simp only [or_self] at h1
  have hL : (0 : ℤ) ≤ (S.L : ℤ) ^ j := by positivity
  have hH : (half S.L j : ℤ) ≤ (S.L : ℤ) ^ j := by exact_mod_cast half_le_pow S j
  have hAbs : |x ν| ≤ 2 * (S.L : ℤ) ^ j := by
    rw [abs_le]
    split_ifs at h1 <;> constructor <;> linarith [h1.1, h1.2]
  have hCast : ((x ν).natAbs : ℤ) ≤ ((2 * S.L ^ j : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]
    push_cast
    exact hAbs
  exact_mod_cast hCast

/-- **The region of a point of `Ω_j` lies in `Ω_{j-1}`**: for `y ∈ Ω_j` and `x` in the region of the level `0` of
`j` levels, the scale of `y + x` is at least `j - 1` (`detB_region_scale` for a point which need not be in `𝐁`). -/
theorem region_scale_gen {S : SeqDom} (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {j : ℕ} {y : Site (SequenceAverages.N0 S)}
    (hyΩ : y ∈ (S.toDomSeq).Ω j) {μ : Fin 4}
    (x : Fin 4 → ℤ) (hx : RelativeAverage.Rg (SequenceAverages.hS S) j μ 0 x) :
    j ≤ (S.toDomSeq).sc (y + fun σ => ((x σ : ℤ) : ZMod (SequenceAverages.N0 S))) + 1 := by
  set p : Site (SequenceAverages.N0 S) := y + fun σ => ((x σ : ℤ) : ZMod (SequenceAverages.N0 S))
  by_contra hc
  push_neg at hc
  have hpn : p ∉ (S.toDomSeq).Ω (j - 1) := fun h => by
    have := ((S.toDomSeq).mem_iff p _).1 h; omega
  have hye : y ∈ (S.toDomSeq).Ω (j - 1 + 1) := by
    rw [show j - 1 + 1 = j by omega]; exact hyΩ
  have hs := (S.toDomSeq).sep' (j - 1) p hpn y hye
  have hRMd : (S.toDomSeq).RM = ((S.R * S.L ^ S.mM : ℕ) : ℝ) := rfl
  have hLd : (S.toDomSeq).L = S.L := rfl
  rw [hRMd, hLd] at hs
  have hd : dinf p y ≤ 2 * S.L ^ j := region_dinf_le_two_scale S y x hx
  have hd' : ((dinf p y : ℕ) : ℝ) ≤ 2 * (S.L : ℝ) ^ j := by
    have := Nat.cast_le (α := ℝ) |>.2 hd; push_cast at this; exact this
  have hj : (S.L : ℝ) ^ j = S.L * (S.L : ℝ) ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
  have h0 : (0 : ℝ) < (S.L : ℝ) ^ (j - 1) := by have := S.Lpos; positivity
  have h1 : 2 * (S.L : ℝ) * (S.L : ℝ) ^ (j - 1) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) * (S.L : ℝ) ^ (j - 1) :=
    mul_le_mul_of_nonneg_right hRM h0.le
  rw [hj] at hd'
  linarith

/-- **`lem:block-average-transports`, the bounds, for every block of a point of `Ω_j`**, at `𝐔 = e^{iA''}U₀`: for
`y ∈ Ω_j` on the lattice `T^{(j)}`, `|Ad_{W_j(y, x)}^{±1}Z| ≤ 2|Z|` (`Wf_bounds_wide` with the scale `j` in place of
`j(y)`; the region of the level `0` lies in `Ω_{j-1}` by `region_scale_gen`). -/
theorem Wlev_bounds_wide (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
      G.carrier ≤ G.complexified →
      ∀ (U0 : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ → (S.toDomSeq).RegWide G S.mM U0 α₀ Set.univ →
      (∀ μ x, U0 μ x ∈ G.carrier) → (S.L : ℝ) ^ 5 * (S.L : ℝ) ^ S.mM * α₀ ≤ c →
      ∀ (A'' : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ), (∀ μ x, A'' μ x ∈ G.lieC) →
      ∀ α₁ : ℝ, 0 ≤ α₁ →
      (∀ i μ x, S.ef x ∈ S.Ω i → S.ef (x + unit _ μ) ∈ S.Ω i → (S.L : ℝ) ^ i * ‖A'' μ x‖ ≤ α₁) →
      α₁ * S.L < c →
      ∀ (j : ℕ) (y : Site (SequenceAverages.N0 S)) (hlat : InLat S.L j y), j ≤ S.k → y ∈ (S.toDomSeq).Ω j →
        ∀ (x : Site (SequenceAverages.N0 S)) (Z : Matrix (Fin N) (Fin N) ℂ),
          ‖Ad (Wlev S (AverageHolo.moveC U0 A'') j y hlat x) Z‖ ≤ 2 * ‖Z‖ ∧
          ‖Ad (Wlev S (AverageHolo.moveC U0 A'') j y hlat x)⁻¹ Z‖ ≤ 2 * ‖Z‖ := by
  classical
  haveI : NeZero N := ⟨by omega⟩
  obtain ⟨cG, CG, C₁F, hcG, hCG, hC₁F, hfl⟩ := RelativeAverage.fluct_lieC_from_data G hGc h₀ hh₀
  obtain ⟨cB, CB, hcB, hCB, hbd⟩ := RelativeAverage.block_transports_bound (N := N) G hGc h₀ hh₀
  obtain ⟨c₂, hc₂, hPL⟩ := RelativeAverage.plaq_levels G hGc hN
  choose ce hce heq using fun ρ : Fin 4 => RelativeAverage.avgM_eq_avgB G hGc h₀ ρ
  set cem := Finset.univ.inf' Finset.univ_nonempty ce
  have hce0 : 0 < cem := (Finset.lt_inf'_iff _).2 fun ρ _ => hce ρ
  have hcele : ∀ ρ, cem ≤ ce ρ := fun ρ => Finset.inf'_le _ (Finset.mem_univ ρ)
  set c := min (min (min (cG / 60) (1 / (62 * (CG + 1)))) (min (min (c₂ / 60) (cem / 60)) (1 / 320)))
    (min (cB / (4 * C₁F + 64)) (Real.log 2 / (2 * (CB + 1) * (4 * C₁F + 4)))) with hc_def
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0 : 0 < c := lt_min (lt_min (lt_min (by positivity) (by positivity))
    (lt_min (lt_min (by positivity) (by positivity)) (by norm_num))) (lt_min (by positivity) (by positivity))
  have hc1 : c ≤ cG / 60 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hc2 : c ≤ 1 / (62 * (CG + 1)) := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc3 : c ≤ c₂ / 60 :=
    (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hc4 : c ≤ cem / 60 :=
    (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hc5 : c ≤ 1 / 320 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hc6 : c ≤ cB / (4 * C₁F + 64) := (min_le_right _ _).trans (min_le_left _ _)
  have hc7 : c ≤ Real.log 2 / (2 * (CB + 1) * (4 * C₁F + 4)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hc0, ?_⟩
  intro S hSL hRM hn hGG U0 α₀ hα0 hreg hU0G hαs A'' hA''c α₁ hα₁ hA''v hαc j y hlat hjk hyΩ x Z
  subst hSL
  set h := SequenceAverages.hS S with hhd
  have hh : 1 ≤ h := hh₀
  set base := LevelsBridge.baseOf h S.mT S.k (c0Of S hlat) j
  set Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  have hLr : Lr = S.L := Lr_hS S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLpos : (0 : ℝ) < S.L := by linarith
  have hLm : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL1
  have hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by nlinarith only [hRM, hLm, hLpos]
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
  have hreg0 : ∀ x' : Fin 4 → ℤ, RelativeAverage.Rg h j 0 0 x' →
      (y + fun σ => ((x' σ : ℤ) : ZMod (SequenceAverages.N0 S))) ∈ (S.toDomSeq).Ω (j - 1) := fun x' hx' => by
    have h1 := region_scale_gen hRM2 hyΩ x' hx'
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
    have hw := (S.toDomSeq).wide_plaquettes_torus (G := G) (m := S.mM) (by exact hRM) hα0 (by exact h320) hreg
      μ' ν' ⟨p0, p1, p2, p3⟩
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
    linarith only [mul_le_mul_of_nonneg_left hsq hα0]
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
  have h2α : ∀ n : ℕ, 2 * (α * K ^ n) ≤ 60 * c := fun n => by
    have := mul_le_mul_of_nonneg_left (hKle1 n) hα
    nlinarith
  -- the cut-off of the complex part
  set b : ℝ := α₁ * S.L * ((S.L : ℝ) ^ j)⁻¹
  set aX : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ :=
    fun ρ z => if ‖A'' ρ z‖ ≤ b then A'' ρ z else 0
  set E : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ := fun ρ z => A'' ρ z - aX ρ z
  set Wfa : (Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →
      ∀ l, Config N (MultiscaleAverages.nn h S.mT S.k l) := fun a l =>
    MultiscaleAverages.Mpow h S.mT S.k (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      (AverageHolo.moveC U0 (a + E)) l
  have hE0 : ∀ ρ x', Lat (Lz h) 0 x' → RelativeAverage.Rg h j 0 0 x' →
      RelativeAverage.Rg h j 0 0 (x' + Lz h ^ 0 • Pi.single ρ 1) → E ρ (img h (base 0) 0 x') = 0 := by
    intro ρ x' _ h1 h2
    rw [show base 0 = y from baseOf_zero S hlat, img_zero]
    rw [pow_zero, one_smul] at h2
    have q1 := hreg0 x' h1
    have q2 := hreg0 _ h2
    rw [cast_add_single1] at q2
    have hv := hA''v (j - 1) ρ _ q1 q2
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
  have hfl' : ∀ l, l ≤ j → ∀ ρ x', Lat (Lz h) l x' → RelativeAverage.Rg h j 0 l x' →
      RelativeAverage.Rg h j 0 l (x' + Lz h ^ l • Pi.single ρ 1) →
      Wfa aX l ρ (img h (base l) l x') = expU (Complex.I • A' l ρ (img h (base l) l x')) * VB l ρ (img h (base l) l x') ∧
        ‖A' l ρ (img h (base l) l x')‖ ≤ a₁ l := by
    intro l hl ρ x' hx1 hx2 hx3
    have hex := hfl j 0 (MultiscaleAverages.nn h S.mT S.k) hn base VB (fun a => BchainV h S.mT S.k VB a)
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
          show AverageHolo.moveC U0 (a + E) ρ (img h (base 0) 0 x') = AverageHolo.moveC U0 a ρ (img h (base 0) 0 x')
          simp only [AverageHolo.moveC, Pi.add_apply, hE0 ρ x' hx' h1 h2, add_zero], rfl⟩)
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
    exact ⟨hex'.choose_spec.2.1, hex'.choose_spec.2.2⟩
  have he0 : 0 ≤ (4 * C₁F + 4) * c := by positivity
  have hecB : (4 * C₁F + 4) * c ≤ cB := by
    have := mul_le_mul_of_nonneg_left hc6 (by positivity : (0 : ℝ) ≤ 4 * C₁F + 4)
    rw [mul_div_assoc'] at this
    have h64 : (4 * C₁F + 4) * cB / (4 * C₁F + 64) ≤ cB := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hcB, hC₁F]
    linarith
  have hCe : 2 * CB * ((4 * C₁F + 4) * c) ≤ Real.log 2 := by
    have := mul_le_mul_of_nonneg_left hc7 (by positivity : (0 : ℝ) ≤ 2 * (CB + 1) * (4 * C₁F + 4))
    have e : 2 * (CB + 1) * (4 * C₁F + 4) * (Real.log 2 / (2 * (CB + 1) * (4 * C₁F + 4))) = Real.log 2 := by
      field_simp
    rw [e] at this
    have : 2 * CB * ((4 * C₁F + 4) * c) ≤ 2 * (CB + 1) * (4 * C₁F + 4) * c := by linarith only [he0]
    linarith
  have h60 : 60 * c ≤ cB := by
    have := mul_le_mul_of_nonneg_left hc6 (by norm_num : (0 : ℝ) ≤ 60)
    have h64 : 60 * (cB / (4 * C₁F + 64)) ≤ cB := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith only [hcB, hC₁F]
    linarith
  have hW := hbd j 0 (MultiscaleAverages.nn h S.mT S.k) hn base VB (Wfa aX) A' (fun l => 2 * (α * K ^ (j - l))) a₁
    ((4 * C₁F + 4) * c) hVB
    (fun l hl ν x' hx1 hx2 hx3 => by
      rw [(hfl' l hl.le ν x' hx1 hx2 hx3).1]; rfl)
    (fun l hl ρ x' hx' q0 q1 => ⟨hbox l hl ρ x' hx' q0 q1, fun ν z hb => by
      obtain ⟨x'', hx'', r0, r1, rfl⟩ := RelativeAverage.box_site (hn l) (base l) hx' q0 q1 hb
      exact (hfl' l hl.le ν x'' hx'' r0 r1).2⟩)
    (fun l _ => ⟨by positivity, by simp only [ha₁]; positivity, by linarith [h2α (j - l)], le_rfl⟩)
    he0 hecB hCe j le_rfl 0 (fun σ => dvd_zero _) (RB_top S j 0).2.1
    ((RelativeAverage.ptEquiv h j).symm
      (fun σ => ⟨SmallFieldBlocks.psi S.toDomSeq j y x σ % (2 * h + 1) ^ j, Nat.mod_lt _ (by positivity)⟩)) Z
  have hXE : aX + E = A'' := by funext ρ z; simp only [E, Pi.add_apply]; abel
  have hWa : Wfa aX = fun l => MultiscaleAverages.Mpow h S.mT S.k (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (AverageHolo.moveC U0 A'') l := by
    funext l
    simp only [Wfa, hXE]
  rw [hWa] at hW
  unfold Wlev
  exact hW

end SFBounds
end CoreLean

end
