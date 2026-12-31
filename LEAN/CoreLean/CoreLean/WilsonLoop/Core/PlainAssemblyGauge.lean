module

public import CoreLean.WilsonLoop.Core.CellSmoothGauge
public import CoreLean.WilsonLoop.Core.PlainOperationFrame
public import CoreLean.WilsonLoop.Core.TwoMovesCurl

/-!
# A local gauge of the comparison minimiser

Core, `lem:chain-far`, `lem:box-gauge` and `prop:interior-schauder`.
The box gauge is taken one layer finer, so that separation supplies
the neighbourhood even next to the edge of the current layer.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices LatticePaths LatticeKappa Transports WalkLocal RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}

/-- The small gauge needed by `IsComparisonMap.plainFrame_of_row_decay`.
Only in the bottom two layers is room in the support asked separately. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_plainSmallGauge (hK : K.IsMinimalOrbit hr hG)
    (hL : 5 ≤ L) :
    ∃ (m₀ : ℕ) (c B : ℝ), 0 < c ∧ 0 ≤ B ∧
    ∀ {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R] {D : DomainSeq S e he R},
    K.Fits D → 27 ≤ R → ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂)
      {M : ℕ}, L ^ m₀ ≤ M → 6 * L ≤ M → M ≤ S.L ^ e →
    ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ K.a₁v → M * (K.B₃ * ε) ≤ c →
    (L : ℝ) ^ 2 * (B * (M * (K.B₃ * ε))) ≤ retainedVectorSchauderGaugeCutoff N →
    ∀ {V : Data G S}, IsRegularData hr D W.sites V ε →
    ∀ x : Site S.size, let j := D.toDomSeq.sc x
    16 * S.L ^ j ≤ S.size → (j ≤ 1 → siteBox x (2 * M) ⊆ W.sites) →
    HasSmallGauge G (S.spacing 0)
      ((axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V).extend 1).toConfig
      x (S.L ^ j) := by
  obtain ⟨m₀, c, B, B', hc, hB, -, hbox⟩ := exists_boxGauge_of_isMinimal hG hL
  refine ⟨m₀, c, B, hc, hB, ?_⟩
  intro S e R he _ D hD hR heM₁ W M hM hML hMe ε hε hεa hεc hcut V hV x j hroom hW
  obtain rfl := hD.L_eq
  let p := j - 1
  let k := S.L ^ j
  let ρ := 4 * k + 2
  let Λ := Cubes.box (fun μ ↦ x μ - (ρ : ZMod S.size)) fun _ ↦ 2 * ρ + 1
  have hj : j ≤ S.k := DomainSeq.sc_le_of_notMem (by
    rw [D.Ω_eq_empty _ (Nat.lt_succ_self _)]
    exact notMem_empty _)
  have hp : p ≤ S.k := (Nat.sub_le _ _).trans hj
  have hpj : j ≤ p + 1 := by unfold p; omega
  have hk : 1 ≤ k := Nat.one_le_pow _ _ S.L_pos
  have hjp : S.L ^ p ≤ k := Nat.pow_le_pow_right S.L_pos (Nat.sub_le _ _)
  have hρ : ρ ≤ M * S.L ^ p := by
    have h₁ : k ≤ S.L * S.L ^ p :=
      (Nat.pow_le_pow_right S.L_pos hpj).trans_eq (pow_succ' _ _)
    have h₂ := Nat.mul_le_mul_right (S.L ^ p) hML
    rw [mul_assoc] at h₂
    unfold ρ
    omega
  have hsub : siteNbhd Λ (M * S.L ^ p) ⊆ W.sites ∩ D.Ω p := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_siteNbhd.1 hz
    have hyx : dinf y x ≤ ρ := dinf_le_of_mem_box_sub hy
    have hzx : dinf z x ≤ 2 * (M * S.L ^ p) := by
      have h := dinf_triangle z y x
      omega
    by_cases hp₀ : p = 0
    · rw [hp₀, D.Ω_zero, inter_univ]
      rw [hp₀, pow_zero, mul_one] at hzx
      exact hW (by unfold p at hp₀; omega) (mem_siteBox.2 hzx)
    have hΩ : z ∈ D.Ω p := by
      by_contra h
      have hx : x ∈ D.Ω (p + 1) := D.mem_toDomSeq_Ω.1
        ((D.toDomSeq.mem_iff x (p + 1)).2 (by unfold p at hp₀ ⊢; omega))
      have hsep := D.sep p (by omega) (by unfold p at hp₀ ⊢; omega) z (mem_compl.2 h) x hx
      have hm : 2 * M ≤ R * S.L ^ e := Nat.mul_le_mul (by omega) hMe
      have hle := Nat.mul_le_mul_right (S.L ^ p) hm
      rw [mul_assoc] at hle
      omega
    exact mem_inter.2 ⟨W.Ω_one_subset (D.Ω_anti (by omega : 1 ≤ p) hΩ), hΩ⟩
  have hmin := (hK.minimiserHyp hD W).isMinimal_axialMinimiser (TransportRule.mean S hr hG)
    (hV.mono hεa)
  obtain ⟨v, A, hf⟩ := hbox hK hD W hM hMe hR hp (by omega : 0 < 2 * ρ + 1) (by omega)
    (by change 16 * k ≤ S.size at hroom; unfold ρ; omega) hsub hε hεa hεc hV hmin
  have hg := hf.isBoxFrame (1 / 2) (by norm_num) (by norm_num)
  have hin (z) (hz : dinf z x ≤ 4 * k + 2) : z ∈ Λ :=
    siteBox_subset_box x ρ (mem_siteBox.2 hz)
  have ha : ((k : ℕ) : ℝ) * S.spacing 0 = S.spacing j := by
    unfold k
    rw [Scales.spacing_eq_pow_mul j, Nat.cast_pow]
  have hab := (S.spacing_monotone hpj).trans_eq (S.spacing_succ p)
  have hsize (z) (hz : dinf z x ≤ 4 * k) :
      unitNorm 1 A (S.spacing j) z ≤ retainedVectorSchauderGaugeCutoff N := by
    have hz' : IsInnerSite Λ z := isInnerSite_of_forall_dinf_le
      (x := x) (r := 4 * k) (fun y h ↦ hin _ (by rwa [dinf_comm])) (by rwa [dinf_comm])
    exact (unitNorm_le_sq_mul (S.spacing_pos j).le (S.spacing_pos p).le
      (Nat.one_le_cast.mpr S.L_pos) hab).trans
      ((mul_le_mul_of_nonneg_left (hf.unitNorm_le z hz') (sq_nonneg _)).trans hcut)
  refine ⟨fun z ↦ if z ∈ Λ then v z else 1, A, fun z ↦ ?_, fun i z hz hz' ↦ ?_,
    fun i l z hz _ _ _ ↦ ?_⟩
  · change (if z ∈ Λ then v z else 1) ∈ G.carrier
    split_ifs with h
    · exact hg.gauge_mem z h
    · exact G.carrier.one_mem
  · have h₁ := hin z (hz.trans (Nat.le_add_right _ _))
    have h₂ := hin (z + unit _ i) (hz'.trans (Nat.le_add_right _ _))
    have hb : (i, z) ∈ bondsIn Λ := mem_bondsIn.2 ⟨h₁, h₂⟩
    refine ⟨GaugeGroup.lie_subset_lieC (hg.form_mem _ hb), ?_, ?_⟩
    · rw [ha]
      exact (mul_norm_le_unitNorm (S.spacing_pos j).le i).trans (hsize z hz)
    · rw [Config.gauge, ite_eq_left h₁, ite_eq_left h₂, smul_smul]
      exact hg.gauge_eq _ hb
  · rw [ha]
    exact (sq_mul_norm_gradU_le_unitNorm (S.spacing_pos j).le (l, i)).trans (hsize z hz)

end CoreLean.WilsonLoop

end
