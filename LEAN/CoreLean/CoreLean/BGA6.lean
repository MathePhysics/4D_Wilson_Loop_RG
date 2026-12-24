module

public import CoreLean.BGA5

@[expose] public section

/-! # `lem:background-admissible`, BGA6: the background is regular on the wide class

The step "the wide class" of the proof of `lem:background-admissible`: a cube `C` of the wide class of the index `j` of
the walk sequence (the old sequence with the block size `M_w`), `10M_wa_j ≤ s_C ≤ 20LM_wa_j`, has its neighbourhood of
the size `21L` boxes in `Ω_{j-1}` (`retained_base_cover_region`), where the plaquettes and the current of a regular
field are bounded at the index `j - 1` (`retained_base_cover_field_bounds`). On the box refined to the grid of the side
`L^{m₁ + j}` of `prop:landau-variants` (`fineSites_refine`) the gauge of that proposition gives `U^{u^{-1}} = e^{ia₀A}`
with the bounds of `eq:regular` to the first order, the constant `B₂L³α` (`retained_base_cover_log_bounds`).
* `regWide_background`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal LatticePaths PairConcrete RetainedUnit RetainedGauge
  SFBounds Blocks

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The background is regular on the wide class of the walk sequence**, with the bounds of the second order (see the
module documentation). -/
theorem regWide_background_two (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) :
    ∃ (c₅ B₂ : ℝ) (m₁ : ℕ), 0 < c₅ ∧ 0 ≤ B₂ ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L →
    ∀ (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw), m₁ ≤ mw →
      6 * (S.L : ℝ) * (21 * S.L : ℕ) * (S.L : ℝ) ^ mw ≤
        (((walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM : ℕ) : ℝ) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → RegularField S hG U α →
      20 * (S.L : ℝ) * (S.L : ℝ) ^ mw * ((S.L : ℝ) ^ 3 * α) ≤ c₅ →
      (walkSeq S n mw hmw hC).toDomSeq.RegWide G (walkSeq S n mw hmw hC).mM U (B₂ * ((S.L : ℝ) ^ 3 * α))
        (dirichletRegularSites (walkSeq S n mw hmw hC) Set.univ) true := by
  obtain ⟨mMin, hBox⟩ := retained_landau_box_at_least R₀ G hG hGc hconn
  have hL3 : 3 ≤ R₀.L := R₀.three_le_L
  have hMargin : 2 ≤ 21 * R₀.L * R₀.L ^ mMin := by
    have := pow_pos R₀.Lpos mMin
    nlinarith
  obtain ⟨c₅, B₂, hc₅, hB₂, hGauge⟩ := hBox mMin (21 * R₀.L) le_rfl le_rfl hL3 R₀.L_odd hMargin
  refine ⟨c₅, B₂, mMin, hc₅, hB₂, ?_⟩
  intro S n hSL mw hmw hC hm₁ hRM U α hα hreg hbud
  set T := walkSeq S n mw hmw hC with hTdef
  have hregT := regularField_walkSeq hG S n mw hmw hC hreg
  have hField := baseFieldBounds_of_regular hG T hα hregT
  have hLp : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  intro j hj c s hc hReg
  -- the cover box on the grid of the walk sequence, and on the grid of the gauge
  obtain ⟨B, M', hRect, hSide, hmj⟩ := retained_base_cover_grid (S := T) c hc
  have hpo : Odd (S.L ^ (mw - mMin)) := S.L_odd.pow
  have hwo : Odd (S.L ^ (mMin + j)) := S.L_odd.pow
  set B' := B.refine (S.L ^ (mw - mMin)) hpo.pos with hB'def
  have hwidth : S.L ^ (mMin + j) * S.L ^ (mw - mMin) = S.L ^ (mw + j) := by
    rw [← pow_add]; congr 1; omega
  have hsites : ∀ margin, B'.fineSites (S.L ^ (mMin + j)) margin = B.fineSites (S.L ^ (mw + j)) margin :=
    fun margin => by rw [hB'def, fineSites_refine B hwo hpo margin, hwidth]
  have hcells : ∀ μ, B'.cells μ * R₀.L ^ mMin = M' := fun μ => by
    rw [← hSide μ, hB'def, ← hSL]
    show B.cells μ * S.L ^ (mw - mMin) * S.L ^ mMin = B.cells μ * T.L ^ T.mM
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm₁]; rfl
  -- the region of the enlarged box
  have hZ : RetainedBaseNeighbourhood T T.mM (21 * S.L) Set.univ Set.univ := fun _ _ _ _ _ _ _ _ => Set.mem_univ _
  have hRegE := retained_base_cover_region (S := T) (R₁ := 21 * S.L) hj le_rfl hRM Set.univ
    (Set.subset_univ _) Set.univ hZ hc hRect hReg
  set Pe := B'.fineSites (S.L ^ (mMin + j)) (21 * S.L * S.L ^ (mMin + j)) with hPedef
  have hPe : ∀ x ∈ Pe, reduceCover (SequenceAverages.N0 T) x ∈ Set.univ ∩ T.toDomSeq.Ω (j - 1) := fun x hx => by
    rw [hPedef, hsites] at hx
    refine hRegE x (B.fineSites_mono_margin _ ?_ hx)
    have : S.L ^ (mMin + j) ≤ S.L ^ (mw + j) := Nat.pow_le_pow_right S.Lpos (by omega)
    exact Nat.mul_le_mul_left _ this
  have hLocal := retained_base_cover_field_bounds (S := T) hG hα hField (hj.trans le_rfl) hPe
  -- the side of the box and the budget
  have hM' : (M' : ℝ) * (S.L : ℝ) ^ j = s := by exact_mod_cast hmj
  have hUpper : (s : ℝ) ≤ 20 * (S.L : ℝ) * (S.L : ℝ) ^ mw * (S.L : ℝ) ^ j := by
    have hh := hc.2.2.2.1
    change s ≤ 20 * S.L * S.L ^ mw * S.L ^ j at hh
    exact_mod_cast hh
  have hSide' : (M' : ℝ) ≤ 20 * (S.L : ℝ) * (S.L : ℝ) ^ mw :=
    le_of_mul_le_mul_right (hM'.trans_le hUpper) (pow_pos hLp _)
  have hBudget : (M' : ℝ) * ((S.L : ℝ) ^ 3 * α) ≤ c₅ :=
    (mul_le_mul_of_nonneg_right hSide' (by positivity)).trans hbud
  -- the gauge of `prop:landau-variants`
  have hGaugeS := hGauge S.k j hj B' M' (fun μ => (hcells μ).le) ⟨0, hcells 0⟩
  rw [← hSL] at hGaugeS
  obtain ⟨u, A, hu, hA, hLink, hA_Bounds⟩ := hGaugeS
    (fun μ z => U μ (reduceCover (SequenceAverages.N0 S) z)) ((S.L : ℝ) ^ 3 * α) (by positivity) hBudget
    (fun μ z _ _ => hreg.1 μ _) hLocal.1 (fun μ x hx hx' hSix => hLocal.2 μ x hx hx' (fun ν hν =>
      ⟨(hSix ν hν).1.swap, (hSix ν hν).2.swap⟩))
  -- the gauge as a regularity of the wide class
  let C := fun μ z => (a0 S : ℂ) • A μ z
  have hBound := retained_base_cover_log_bounds (S := T) (B'.fineSites (S.L ^ (mMin + j)) 0) j _ A hA_Bounds
  have hLe : B₂ * (M' : ℝ) * ((S.L : ℝ) ^ 3 * α) ≤ ((s : ℝ) / (S.L : ℝ) ^ j) * (B₂ * ((S.L : ℝ) ^ 3 * α)) := by
    rw [show (s : ℝ) / (S.L : ℝ) ^ j = M' from (div_eq_iff (pow_pos hLp _).ne').2 hM'.symm]
    exact le_of_eq (by ring)
  have hD : ∀ {z : Blocks.Zp}, z ∈ Blocks.Box c s → z ∈ B'.fineSites (S.L ^ (mMin + j)) 0 := fun {z} hz => by
    rw [hsites]
    change z ∈ B.fineSites (T.L ^ (T.mM + j)) 0
    rw [hRect]
    exact hz
  have hDE : B'.fineSites (S.L ^ (mMin + j)) 0 ⊆ Pe := B'.fineSites_mono_margin _ (Nat.zero_le _)
  refine ⟨fun z => (u z)⁻¹, C, fun z hz => G.carrier.inv_mem (hu z (hDE (hD hz))), ?_, ?_, ?_⟩
  · intro μ z hz hz'
    obtain ⟨hv, _, _⟩ := hBound μ z (hD hz)
    refine ⟨G.smul_mem_lie (hA μ z) (a0 S), ?_, ?_⟩
    · change (u z)⁻¹ * U μ (Blocks.proj (N := SequenceAverages.N0 S) z) * ((u (z + Blocks.DomSeq.ez μ))⁻¹)⁻¹ =
        expU (Complex.I • C μ z)
      rw [inv_inv]
      exact hLink μ z (hDE (hD hz)) (hDE (hD hz'))
    · exact (le_div_iff₀ (pow_pos hLp j)).2 ((mul_comm _ _).le.trans (hv.trans hLe))
  · intro μ ν z hz _ _ _
    have hd := (hBound ν z (hD hz)).2.1 μ
    have hd' := (le_div_iff₀ (pow_pos (pow_pos hLp j) 2)).2 ((mul_comm _ _).le.trans (hd.trans hLe))
    rw [← pow_mul, mul_comm j 2] at hd'
    exact hd'
  · intro _ μ z hz
    have hzz : z ∈ Blocks.Box c s := hz z (by simp [Blocks.supZ])
    have hd := (hBound μ z (hD hzz)).2.2
    have hd' := (le_div_iff₀ (pow_pos (pow_pos hLp j) 3)).2 ((mul_comm _ _).le.trans (hd.trans hLe))
    rw [← pow_mul, mul_comm j 3] at hd'
    exact hd'

/-- `regWide_background_two` with the bounds of the first order only. -/
theorem regWide_background (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) :
    ∃ (c₅ B₂ : ℝ) (m₁ : ℕ), 0 < c₅ ∧ 0 ≤ B₂ ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L →
    ∀ (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw), m₁ ≤ mw →
      6 * (S.L : ℝ) * (21 * S.L : ℕ) * (S.L : ℝ) ^ mw ≤
        (((walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM : ℕ) : ℝ) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → RegularField S hG U α →
      20 * (S.L : ℝ) * (S.L : ℝ) ^ mw * ((S.L : ℝ) ^ 3 * α) ≤ c₅ →
      (walkSeq S n mw hmw hC).toDomSeq.RegWide G (walkSeq S n mw hmw hC).mM U (B₂ * ((S.L : ℝ) ^ 3 * α))
        (dirichletRegularSites (walkSeq S n mw hmw hC) Set.univ) := by
  obtain ⟨c₅, B₂, m₁, hc₅, hB₂, H⟩ := regWide_background_two G hG hGc hconn R₀
  refine ⟨c₅, B₂, m₁, hc₅, hB₂, fun S n hSL mw hmw hC hm₁ hRM U α hα hreg hbud j hj c s hc hR => ?_⟩
  obtain ⟨u, A, h1, h2, h3, -⟩ := H S n hSL mw hmw hC hm₁ hRM U α hα hreg hbud j hj c s hc hR
  exact ⟨u, A, h1, h2, h3, fun h => by cases h⟩

end WalkFamilies
end CoreLean
