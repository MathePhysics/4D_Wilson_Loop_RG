module

public import CoreLean.CoverPolarisation
public import CoreLean.BGA6
public import CoreLean.CubeAsm7
public import CoreLean.LAPairQY
public import CoreLean.WilsonLoop.Core.VariationalCovariance
public import CoreLean.LAVgCongr
public import CoreLean.LAFieldCongrLocal
public import CoreLean.LAZGeom
public import CoreLean.SecondEntry10
public import CoreLean.LAStepFamilies

@[expose] public section

/-! # The second equation at the background of a step

BALABAN_CORE.tex, `thm:critical` at the background `U_{n+1}` for the walk sequence: `G̃(J)J = 0` for the current `J` of the
background, which is critical for the old sequence (`critical_oldSeq`) and regular on the support of the step.
* `step_second_zero`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages RetainedVariational RetainedGauge WalkFamilies WalkLocal SequenceOperators

variable {N : ℕ} [NeZero N]

/-- **`G̃(J)J = 0` at the background of a step** for its current `J`, on a wide Dirichlet domain `Ω_D` which is the torus or a
union of cubes of side `M_wa₀`: `U` is critical for the old sequence, hence critical on the support `Ω_D`
(`retained_support_critical_iff`), and `thm:support` applies on `Ω_D` with the continuation `U`, which is regular on the
support `W` of the step and the identity outside it. -/
theorem step_second_zero (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) :
    ∃ mw₀ : ℕ, ∀ mw : ℕ, mw₀ ≤ mw → ∃ X c : ℝ, 0 < c ∧ ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k →
      10 * S.L ^ S.mM < S.L ^ S.mT → 27 ≤ S.R → S.Ω (n + 2) = ∅ → X ≤ (S.L : ℝ) ^ S.mM →
    ∀ (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) (ΩD : Set (Tor (ellT S.L S.mT))),
      S.IsWide ΩD → (∀ hM hR, WalkBridge.GridDirichlet (walkSeq S n mw hmw' hC) hM hR ΩD) →
    ∀ (RW : ℕ) (W : Set (Site (SequenceAverages.N0 S))), IsWalkSupport S n mw RW ΩD W →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ c → (∀ μ x, U μ x ∈ G.carrier) →
      (∀ μ x, x ∉ bondsOf W μ → U μ x = 1) → RetainedBaseFieldBounds (S := S) hG W U α → CriticalField S hG U →
      retainedSecondProjectedGreen (S := walkSeq S n mw hmw' hC) hG ΩD U
        (current (PairConcrete.aC (walkSeq S n mw hmw' hC)) hG U)
        (current (PairConcrete.aC (walkSeq S n mw hmw' hC)) hG U) = 0 := by
  obtain ⟨P, m₁, R₁, ρ, c, cBox, BBox, a₄, B_H, C₆, a₅, B₅, hm3, -, -, -, -, hc, -, -, -, -, -, ha₅, -, -, H⟩ :=
    retained_critical_supported_uniform R₀ hG hGc hconn 3
  have hL0 : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
  have hC0 : 0 < retainedPlaquetteCoefficient R₀.L R₁ BBox := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨m₁ + (24 + 5 * R₁), fun mw hmwR => ?_⟩
  have hmw : m₁ ≤ mw := (Nat.le_add_right _ _).trans hmwR
  refine ⟨max ρ ((12 * R₀.L * R₀.L ^ mw : ℕ) : ℝ),
    min c (a₅ / (((R₀.L : ℝ) ^ m₁ + 1) * retainedPlaquetteCoefficient R₀.L R₁ BBox)), lt_min hc (by positivity), ?_⟩
  intro S n hSL hn h10 h27 hΩ hX hmw' hC ΩD hWd hD RW W hW U α hα hαc hUG hUW hreg hcrit
  obtain ⟨hX1, hX2⟩ := max_le_iff.1 hX
  have hmwS : mw ≤ S.mM := hmw'
  have hm₁S : m₁ ≤ S.mM := hmw.trans hmwS
  have hMR : S.L ^ S.mM ≤ S.R * S.L ^ S.mM := Nat.le_mul_of_pos_left _ S.one_le_R
  have hwM : S.L ^ m₁ ≤ S.L ^ S.mM := Nat.pow_le_pow_right S.Lpos hm₁S
  have hX2 : 12 * S.L * S.L ^ mw ≤ S.L ^ S.mM := by
    rw [← hSL] at hX2
    exact_mod_cast hX2
  have hsplit : S.L ^ S.mM = S.L ^ (S.mM - mw) * S.L ^ mw := by rw [← pow_add, Nat.sub_add_cancel hmwS]
  have hR12 : 12 * S.L ≤ S.R * S.L ^ (S.mM - mw) :=
    (Nat.le_of_mul_le_mul_right (hsplit ▸ hX2) (pow_pos S.Lpos _)).trans (Nat.le_mul_of_pos_left _ S.one_le_R)
  have hRM2 : 2 * S.L ≤ S.R * S.L ^ S.mM := by
    have h1 : 12 * S.L ≤ 12 * S.L * S.L ^ mw := Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _)
    omega
  have h27m : ∀ m, 3 ≤ m → 12 ≤ S.L ^ m := fun m hm =>
    (by norm_num : 12 ≤ 3 ^ 3).trans ((Nat.pow_le_pow_left S.three_le_L 3).trans (Nat.pow_le_pow_right S.Lpos hm))
  -- the old sequence with the block size `L^{m₁}`
  have hprod : (reblockOf (oldSeq S n) m₁ hm₁S).R * (reblockOf (oldSeq S n) m₁ hm₁S).L ^
      (reblockOf (oldSeq S n) m₁ hm₁S).mM = S.R * S.L ^ S.mM :=
    retained_plaquette_reblock_product (oldSeq S n) hm₁S (retained_base_cells hm₁S)
  have hWT : (reblockOf (oldSeq S n) m₁ hm₁S).IsWide ΩD := isWide_oldSeq n hWd
  have hcol : SupportCollar (reblockOf (oldSeq S n) m₁ hm₁S) ((reblockOf (oldSeq S n) m₁ hm₁S).ef ⁻¹' ΩD) := by
    intro x y hy hxy
    rcases hWT with h | h
    · exact h ▸ Set.mem_univ _
    · exact h _ ⟨y, hy, hxy.trans (mul_le_mul_of_nonneg_right (by norm_num) (Lattices.sp_pos S.Lpos 1).le)⟩
  have hR12' : 12 * S.L ≤ (retainedBaseReblock (oldSeq S n) m₁ hm₁S (retained_base_cells hm₁S)).R :=
    hR12.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right S.Lpos (Nat.sub_le_sub_left hmw _)))
  have hgrid := cells_of_gridDirichlet (reblockOf (oldSeq S n) m₁ hm₁S) (h27m m₁ hm3) hR12'
    (gridDirichlet_reblock (oldSeq S n) m₁ hm₁S hmw hmwS (retained_base_cells hm₁S)
      (cells_of_gridDirichlet (walkSeq S n mw hmw' hC) (h27m mw (hm3.trans hmw)) hR12 (hD _ _)) (h27m m₁ hm3) hR12')
  have hcells : ∃ C : Set (Tor (ellT S.L S.mT)), C ⊆ Lat (ellT S.L S.mT) (((S.L ^ m₁ : ℕ) : ℝ) * sp S.L S.k 0) ∧
      ΩD = ⋃ x ∈ C, cell (((S.L ^ m₁ : ℕ) : ℝ) * sp S.L S.k 0) x := by
    rcases hgrid with h | h
    · refine ⟨_, subset_rfl, h.trans (Set.eq_univ_of_forall fun x => ?_).symm⟩
      obtain ⟨y, hy, hxy⟩ := cells_cover (p := ellT S.L S.mT)
        (mul_pos (Nat.cast_pos.2 (pow_pos S.Lpos m₁)) (Lattices.sp_pos (k := S.k) S.Lpos 0)) x
      exact Set.mem_iUnion₂.2 ⟨y, hy, hxy⟩
    · exact h
  have hregT : RetainedBaseFieldBounds (S := reblockOf (oldSeq S n) m₁ hm₁S) hG W U α := baseFieldBounds_oldSeq hG S n hreg
  have hnb : RetainedBaseNeighbourhood (reblockOf (oldSeq S n) m₁ hm₁S) m₁ R₁ ΩD W := hW.neighbourhood (by
    have h1 : 24 + 5 * R₁ ≤ S.L ^ (24 + 5 * R₁) := (Nat.lt_pow_self (by have := S.three_le_L; omega)).le
    calc (24 + 5 * R₁) * S.L ^ m₁ ≤ S.L ^ (24 + 5 * R₁) * S.L ^ m₁ := Nat.mul_le_mul_right _ h1
      _ = S.L ^ (m₁ + (24 + 5 * R₁)) := by rw [← pow_add, add_comm]
      _ ≤ S.L ^ mw := Nat.pow_le_pow_right S.Lpos hmwR)
  have hext : retainedBaseGaugeExtension (S := reblockOf (oldSeq S n) m₁ hm₁S) W U = U := by
    funext i x
    unfold retainedBaseGaugeExtension
    split_ifs with h
    · rfl
    · exact (hUW i x h).symm
  have hcritT : CriticalField (reblockOf (oldSeq S n) m₁ hm₁S) hG U := critical_oldSeq hG S hn hΩ hRM2 hcrit
  have hsm : ((R₀.L : ℝ) ^ m₁ + 1) * (retainedPlaquetteCoefficient R₀.L R₁ BBox * α) ≤ a₅ := by
    have h := (le_div_iff₀ (by positivity)).1 (hαc.trans (min_le_right _ _))
    linarith only [h]
  have h16 : (16 : ℝ) ≤ ellT S.L S.mT := by
    have h1 : 1 ≤ S.L ^ S.mM := Nat.one_le_pow _ _ S.Lpos
    have h2 : (10 : ℝ) ≤ (S.L : ℝ) ^ S.mT := by exact_mod_cast (by omega : 10 ≤ S.L ^ S.mT)
    unfold ellT
    linarith only [h2]
  have h := (H (reblockOf (oldSeq S n) m₁ hm₁S) hSL rfl
    (by rw [hprod]; exact hX1.trans (by exact_mod_cast hMR)) h16
    (lt_of_le_of_lt (Nat.mul_le_mul_left 10 hwM) h10) ΩD hWT hcol hcells W hnb
    U α hα (hαc.trans (min_le_left _ _)) (fun i x _ => hUG i x) hregT hsm).1
  rw [hext] at h
  obtain ⟨-, -, D, F₀, F₁, -, -, -, hZ⟩ := h
  have hz := (hZ ((retained_support_critical_iff (reblockOf (oldSeq S n) m₁ hm₁S) hG _ hcol
    (by rw [hprod]; exact hRM2) U).1 hcritT)).2.1
  have e₁ := LinearMap.congr_fun (secondGreen_reblock (ΩD := ΩD) hG S n m₁ hm₁S U
    (current (PairConcrete.aC (oldSeq S n)) hG U)) (current (PairConcrete.aC (oldSeq S n)) hG U)
  have e₂ := LinearMap.congr_fun (secondGreen_reblock (ΩD := ΩD) hG S n mw hmwS U
    (current (PairConcrete.aC (oldSeq S n)) hG U)) (current (PairConcrete.aC (oldSeq S n)) hG U)
  exact e₂.trans (e₁.symm.trans hz)

end RetainedUnit
end CoreLean
