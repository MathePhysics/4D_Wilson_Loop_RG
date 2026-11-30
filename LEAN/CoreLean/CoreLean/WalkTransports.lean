/-
`lem:block-average-transports` of BALABAN_CORE.tex at `𝐔 = e^{iA''}U₀`, `U₀` regular on the whole wide class: the
transports `W_𝐔(y, x)` of the blocks of the points of `𝐁` lie in `G^c`. The levels of the real background are taken with
the average of `def:average` (the chart of `G`), which has values in `G` everywhere; on the regions of the blocks they are
the levels with the series `Log` (`avgM_eq_avgB`), by the plaquette bounds of `plaq_levels`, which start from the
plaquettes of `U₀` on `Ω_{j-1}` (`wide_plaquettes_torus`, `lem:wide-class`(ii)).

* `VBchain`, `BchainV`, `gchainV`: the levels with the chart of `G`, and the forms and gauge transformations relative to
  them;
* `Wf_mem_Gc_wide`: `W_𝐔(y, x) ∈ G^c`;
* `Gp_walks_wide`: `Gp_walks` without the hypothesis on the transports.
-/
import CoreLean.WalkConcrete

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing LatticeKappa

variable {N : ℕ}

section Chains

variable (h m k : ℕ)

/-- **The levels with the average of `def:average`**: `V_0 = U`, `V_{l+1}(y) = M_G(V_l)(Ly)`. -/
def VBchain (G : GaugeGroup N) (U : Config N (MultiscaleAverages.nn h m k 0)) :
    ∀ l, Config N (MultiscaleAverages.nn h m k l)
  | 0 => U
  | l + 1 => fun ρ y => avgB G (VBchain G U l) (MultiscaleAverages.up h m k l y) ρ (2 * h + 1)
      (BlockPaths.offP h) (BlockPaths.ordG h)

/-- The forms of the levels relative to the levels `V_l`: `B'_{l+1}(y) = (1/i)Log𝓜_{V_l}(B'_l)(Ly)`. -/
def BchainV (V : ∀ l, Config N (MultiscaleAverages.nn h m k l))
    (A0 : Fin 4 → Site (MultiscaleAverages.nn h m k 0) → Matrix (Fin N) (Fin N) ℂ) :
    ∀ l, Fin 4 → Site (MultiscaleAverages.nn h m k l) → Matrix (Fin N) (Fin N) ℂ
  | 0 => A0
  | l + 1 => fun ρ y => RelativeAverage.relLog (V l) (BchainV V A0 l) (MultiscaleAverages.up h m k l y) ρ h

/-- The gauge transformations of the levels relative to `V_l`: `g'_{l+1}(y) = g'_l(Ly)·(site factor)`. -/
def gchainV (V : ∀ l, Config N (MultiscaleAverages.nn h m k l))
    (A0 : Fin 4 → Site (MultiscaleAverages.nn h m k 0) → Matrix (Fin N) (Fin N) ℂ) :
    ∀ l, Site (MultiscaleAverages.nn h m k l) → (Matrix (Fin N) (Fin N) ℂ)ˣ
  | 0 => fun _ => 1
  | l + 1 => fun y => gchainV V A0 l (MultiscaleAverages.up h m k l y) *
      RelativeAverage.siteFactor (V l) (BchainV h m k V A0 l) (MultiscaleAverages.up h m k l y) h

/-- The levels with the chart of `G` have values in `G` (`lem:average`(i)). -/
lemma VBchain_mem (G : GaugeGroup N) (hG : IsClosed G.mats) (U : Config N (MultiscaleAverages.nn h m k 0))
    (hU : IsGField G U) : ∀ l, IsGField G (VBchain h m k G U l)
  | 0 => fun ρ y => by rw [VBchain]; exact hU ρ y
  | l + 1 => fun ρ y => by
      rw [VBchain]; unfold avgB
      exact GaugeGroup.avg_mem hG _ _ _ _ ((VBchain_mem G hG U hU l).hol_mem _)

end Chains

/-- The site `y + (x + e_ρ)` is `(y + x) + e_ρ`. -/
lemma cast_add_single1 {n : ℕ} [NeZero n] (y : Site n) (x : Fin 4 → ℤ) (ρ : Fin 4) :
    (y + fun σ => ((((x + Pi.single ρ 1 : Fin 4 → ℤ)) σ : ℤ) : ZMod n)) =
      (y + fun σ => ((x σ : ℤ) : ZMod n)) + CoreLean.unit n ρ := by
  funext σ
  simp only [Pi.add_apply, CoreLean.unit]
  by_cases hσ : σ = ρ
  · subst hσ; simp; ring
  · simp [Pi.single_eq_of_ne hσ]

set_option maxHeartbeats 12800000 in
/-- **`lem:block-average-transports` at `𝐔 = e^{iA''}U₀`**: there is `c > 0` such that for `U₀` with values in `G`,
regular on the whole wide class with `L⁵M α₀ ≤ c`, and `A''` with values in `𝔤^c`, `a_i|A''| ≤ α₁` on the bonds of
`Ω_i`, `α₁L < c`, the transports `W_𝐔(y, x)` of the blocks of the points of `𝐁` lie in `G^c`. -/
theorem Wf_mem_Gc_wide (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) :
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
      ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y,
        Wf S (AverageHolo.moveC U0 A'') y x ∈ G.complexified := by
  classical
  haveI : NeZero N := ⟨by omega⟩
  obtain ⟨cG, CG, hcG, hCG, hmem⟩ := RelativeAverage.block_transports_mem_Gc_from_data G hGc h₀ hh₀
  obtain ⟨c₂, hc₂, hPL⟩ := RelativeAverage.plaq_levels G hGc hN
  choose ce hce heq using fun ρ : Fin 4 => RelativeAverage.avgM_eq_avgB G hGc h₀ ρ
  set cem := Finset.univ.inf' Finset.univ_nonempty ce
  have hce0 : 0 < cem := (Finset.lt_inf'_iff _).2 fun ρ _ => hce ρ
  have hcele : ∀ ρ, cem ≤ ce ρ := fun ρ => Finset.inf'_le _ (Finset.mem_univ ρ)
  set c := min (min (cG / 60) (1 / (62 * (CG + 1)))) (min (min (c₂ / 60) (cem / 60)) (1 / 320)) with hc_def
  have hc0 : 0 < c := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (lt_min (by positivity) (by positivity)) (by norm_num))
  have hc1 : c ≤ cG / 60 := (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c ≤ 1 / (62 * (CG + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : c ≤ c₂ / 60 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hc4 : c ≤ cem / 60 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc5 : c ≤ 1 / 320 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hc0, ?_⟩
  intro S hSL hRM hn hGG U0 α₀ hα0 hreg hU0G hαs A'' hA''c α₁ hα₁ hA''v hαc y hy x hx
  subst hSL
  set h := SequenceAverages.hS S with hhd
  have hh : 1 ≤ h := hh₀
  obtain ⟨hlat, hjk, -⟩ := detB_facts S hy
  set j := (S.toDomSeq).sc y
  set base := LevelsBridge.baseOf h S.mT S.k (c0Of S hlat) j
  set Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  have hLr : Lr = S.L := Lr_hS S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLpos : (0 : ℝ) < S.L := by linarith
  have hLm : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL1
  have hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by nlinarith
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
    nlinarith [this]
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
  have hW := hmem j 0 (MultiscaleAverages.nn h S.mT S.k) hn base VB (fun a => BchainV h S.mT S.k VB a)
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
    hGG aX
    (fun ρ z => by
      simp only [aX]; split_ifs
      · exact hA''c ρ z
      · exact ⟨0, G.zero_mem_lie, 0, G.zero_mem_lie, by simp⟩)
    (by
      have hpos : (0 : ℝ) < ((S.L : ℝ) ^ j)⁻¹ := by positivity
      have hb' : b < c * (Lr ^ j)⁻¹ := by
        rw [hLr]; simp only [b]; exact mul_lt_mul_of_pos_right hαc hpos
      refine lt_of_le_of_lt ?_ hb'
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ρ => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun z => ?_
      simp only [aX]; split_ifs with hz
      · exact hz
      · rw [norm_zero]; positivity)
    j le_rfl 0 (fun σ => dvd_zero _) (RB_top S j 0).2.1
    ((RelativeAverage.ptEquiv h j).symm
      (fun σ => ⟨SmallFieldBlocks.psi S.toDomSeq j y x σ % (2 * h + 1) ^ j, Nat.mod_lt _ (by positivity)⟩))
  have hXE : aX + E = A'' := by funext ρ z; simp only [E, Pi.add_apply]; abel
  have hWa : Wfa aX = fun l => MultiscaleAverages.Mpow h S.mT S.k (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (AverageHolo.moveC U0 A'') l := by
    funext l
    simp only [Wfa, hXE]
  rw [hWa] at hW
  unfold Wf
  rw [dif_pos hlat]
  exact hW

end SFBounds

namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds WalkBridge PartitionUnity WalksG CompressedInverse

variable {N : ℕ}

set_option maxHeartbeats 12800000 in
/-- **`thm:walks` for the concrete `G'` (Dirichlet domain the torus)**: under the hypotheses of `walks_wide`, for a gauge
field `U₀` with values in `G` and `L⁵M α₀ ≤ c`, `α₁L < c`,
`G'f = a₀²π((Σ_n Σ_{q₀} Σ_{walks} walk term)f)`; the transports lie in `G^c` by `Wf_mem_Gc_wide`. -/
theorem Gp_walks_wide [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ mw : ℕ, ∃ C1 C2 : ℝ,
      ∀ (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
        (heM : e + 1 ≤ S.mM), S.L = L → 3 ≤ S.mM → mw ≤ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m0 ≤ m' →
        21 * L ≤ S.L ^ (e - m') → 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ (U0 : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ → (S.toDomSeq).RegWide G S.mM U0 α₀ Set.univ →
        (∀ μ x, U0 μ x ∈ G.carrier) → (S.L : ℝ) ^ 5 * (S.L : ℝ) ^ S.mM * α₀ ≤ c →
        ∀ (A'' : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ), (∀ μ x, A'' μ x ∈ G.lieC) →
        ∀ α₁ : ℝ, 0 ≤ α₁ → α₁ * S.L < c →
        (∀ i μ x, S.ef x ∈ S.Ω i → S.ef (x + unit _ μ) ∈ S.Ω i → (S.L : ℝ) ^ i * ‖A'' μ x‖ ≤ α₁) →
        (∀ i μ ν x, S.ef x ∈ S.Ω i → S.ef (x + unit _ μ) ∈ S.Ω i → S.ef (x + unit _ ν) ∈ S.Ω i →
          S.ef (x + unit _ μ + unit _ ν) ∈ S.Ω i →
          ((S.L : ℝ) ^ i) ^ 2 * ‖Ad (U0 μ x) (A'' ν (x + unit _ μ)) - A'' ν x‖ ≤ α₁) →
        ∀ U : Config N (SequenceAverages.N0 S), (∀ μ x, U μ x = expU (Complex.I • A'' μ x) * U0 μ x) →
        20 * (S.L : ℝ) ^ (S.mM + 3) * α₀ + (S.L : ℝ) ^ 2 * α₁ ≤ 1 / 32 →
        18 * (S.L : ℝ) ^ 2 * (20 * (S.L : ℝ) ^ (S.mM + 3) * α₀ + (S.L : ℝ) ^ 2 * α₁) ≤ a →
        (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
          ∀ f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ,
            SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 Set.univ f =
              (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • SequenceOperators.piF0 hG Set.univ
                ((∑' n : ℕ, ∑ q₀, ∑ g : Fin n → (WalkBridge.toScales S hM hR).Idx,
                  walkTerm (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀ (List.ofFn g)) f) := by
  obtain ⟨c, hc, hWG⟩ := Wf_mem_Gc_wide ((L - 1) / 2) (by omega) G hGc hN
  obtain ⟨m0, hm0, a, ha, mw, C1, C2, hT⟩ := Gp_walks G hGc hG hN hconn L hL
  refine ⟨c, hc, m0, hm0, a, ha, mw, C1, C2, ?_⟩
  intro S hM hR e m' hme heM hSL hM3 hmw hTor he hm hRe hRM U0 α₀ hα0 hreg hU0G hαs A'' hA''c α₁ hα₁ hαc hA''v
    hA''d U hU hsum hsa hr1 f
  have hL3 : 3 ≤ S.L := hSL ▸ hL
  have hmT : 2 ≤ S.mT := by
    by_contra hc'
    push_neg at hc'
    have : S.L ^ S.mT ≤ S.L ^ S.mM := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hhS : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hSL]
  have hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l := by
    intro l
    have hLe := SequenceAverages.L_eq S
    unfold MultiscaleAverages.nn
    rw [← hLe]
    have h2 : S.L ^ 2 ≤ S.L ^ (S.mT + (S.k - l)) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  have hUe : U = AverageHolo.moveC U0 A'' := funext fun μ => funext fun x => hU μ x
  have hWc := hWG S hhS hRM hn hGG U0 α₀ hα0 hreg hU0G hαs A'' hA''c α₁ hα₁ hA''v hαc
  exact hT S hM hR hme heM hSL hM3 hmw hTor he hm hRe hRM U0 α₀ hα0 hreg hU0G A'' hA''c α₁ hα₁ hA''v hA''d U hU
    (fun y hy x hx => by rw [hUe]; exact hWc y hy x hx) hsum hsa hr1 f

end WalkLocal

end CoreLean

end
