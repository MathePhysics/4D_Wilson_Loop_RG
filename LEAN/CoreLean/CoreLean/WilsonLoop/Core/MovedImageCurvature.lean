module

public import CoreLean.WilsonLoop.Core.MovedFamilyPoint
public import CoreLean.WilsonLoop.Core.TransportCorrectionDifference
import CoreLean.WilsonLoop.Core.ChangeOfBaseLocalAverages
import CoreLean.WilsonLoop.Core.CurvatureDefectReal
import CoreLean.WilsonLoop.Core.DivergenceFormsCongr
import CoreLean.WilsonLoop.Core.MovedAverageCurvature
import CoreLean.WilsonLoop.Core.RegularAverageRemainder
import CoreLean.WilsonLoop.Core.SourceMapLocality
import CoreLean.WilsonLoop.Core.TrivialPairMembership

/-!
# Curvature of the image of a moved pair

Supplement `lem:moved-image` and `eq:moved-image-two-form`. The comparison applies on the
one-site outer layer by extending the configuration and field from the six-block collar.
The minimum distance between distinct sites gives the Hölder estimate from the supremum.

## Main statements

* `exists_realPull_values_near`, `realPull_K_mem_lie`: the values of the pull-back in `G` and `𝔤`.
* `exists_realPull_curvature_le`: the curvature of the pulled configuration.
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  RetainedVariational PairConcrete LatticePaths WilsonLoop Blocks BlockPaths LatticeKappa
  PairTerms RegularAverages RelativeAverage RetainedUnit Transports AxialReference BlockHolonomies

namespace Lattices.SeqDom.IsLocalShift

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {A : SeqDom}

local notation "Fine" => SequenceAverages.N0
local notation "Coarse" => nn (hS A) A.mT (A.k + 1) 1
local notation "toA" => nn_succ_succ (hS A) A.mT A.k 0

/-- The real pair of run B with its current over the fixed base, Supplement `lem:moved-image`. -/
def realForms (s : A.IsLocalShift) (hG : G.LieInput) (U : Config N (Fine s.fine))
    (Z : Form1 N (Fine s.fine)) : BaseForms N s.fine where
  A := Z
  K := curv (aC s.fine) hG (expMul (aC s.fine) Z U)
  ψ := 0
  p := transportCorrection (aC s.fine) hG U Z

/-- The correction restores the current in Supplement `lem:moved-image`. -/
theorem second_realForms (s : A.IsLocalShift) (hG : G.LieInput) (U : Config N (Fine s.fine))
    (Z : Form1 N (Fine s.fine)) :
    (s.realForms hG U Z).second U = current (aC s.fine) hG (expMul (aC s.fine) Z U) := by
  funext μ x
  simp [realForms, transportCorrection, current, BaseForms.second, D0, Dfw, Ad]

/-- Pull-back of the real pair of Supplement `lem:moved-image` by `eq:pull-back`. -/
def realPull (s : A.IsLocalShift) (hG : G.LieInput) (U : Config N (Fine s.fine))
    (Z : Form1 N (Fine s.fine)) : BaseForms N A :=
  s.pullForms U (s.torusLiftT U) (s.realForms hG U Z)

variable {s : A.IsLocalShift} {j : ℕ} {X : Set (Tor (ellT A.L A.mT))}
  {U : Config N (Fine s.fine)} {αr ρ : ℝ}

/-- The five-block neighbourhood of a site one step from the domain is in the six-block
collar of Supplement `lem:moved-image`. -/
theorem mem_plusCollar_near {y : Site Coarse}
    (hy : ∃ x ∈ fineSet A X, dinf (y.cast toA) x ≤ 1)
    (z : Site (Fine s.fine)) (hz : dinf z (up (hS A) A.mT (A.k + 1) 0 y) ≤ 5 * (2 * hS A + 1)) :
    z ∈ plusCollar s X := by
  obtain ⟨x, hx, hd⟩ := hy
  obtain ⟨w, rfl⟩ := Site.cast_surjective toA x
  rw [dinf_cast] at hd
  refine mem_plusCollar_of_dinf_up_le (mem_coarseSites.2 hx)
    ((dinf_triangle z (up (hS A) A.mT (A.k + 1) 0 y) _).trans ?_)
  exact (add_le_add hz ((dinf_up_le (Nat.succ_pos A.k) y w).trans
    (Nat.mul_le_mul_left _ hd))).trans (by omega)

/-- The plaquettes read by `Q^{(2)}_1` at a site in the one-step neighbourhood
of `X` are in the fine collar, Supplement `lem:moved-image`. -/
theorem plaqIn_plusCollar_of_offset {y : Site Coarse}
    (hy : ∃ x ∈ fineSet A X, dinf (y.cast toA) x ≤ 1)
    {w : Fin 4 → ℤ} (hw : ∀ i, |w i| ≤ 5 * (hS A : ℤ)) (μ ν : Fin 4) :
    PlaqIn (plusCollar s X : Set (Site (Fine s.fine))) μ ν
      (ofs (up (hS A) A.mT (A.k + 1) 0 y) w) := by
  have hc := mem_plusCollar_near (s := s) hy
  have hd := GridMaps.dinf_ofs_self_le (up (hS A) A.mT (A.k + 1) 0 y)
    (B := 5 * hS A) (w := w) (by exact_mod_cast hw)
  exact ⟨hc _ (hd.trans (by omega)), hc _ ((WalkFamilies.dinf_add_succ hd).trans (by omega)),
    hc _ ((WalkFamilies.dinf_add_succ hd).trans (by omega)),
    hc _ ((WalkFamilies.dinf_add_succ (WalkFamilies.dinf_add_succ hd)).trans (by omega))⟩

omit [NeZero N] in
/-- The moved field and the average of run A at a bond within two steps of a site in the
one-step neighbourhood of `X` read only the collar, Supplement `lem:moved-image`. -/
private theorem average_congr_near
    {U' : Config N (Fine s.fine)} {Z Z' : Form1 N (Fine s.fine)}
    (hU : EqOnBondsIn (plusCollar s X) U U') (hZ : EqOnBondsIn (plusCollar s X) Z Z')
    {y : Site Coarse} (hy : ∃ x ∈ fineSet A X, dinf (y.cast toA) x ≤ 1)
    {w : Site Coarse} (hw : dinf w y ≤ 2) (κ : Fin 4) :
    firstMovedField U (aC s.fine) Z κ (w.cast toA) =
      firstMovedField U' (aC s.fine) Z' κ (w.cast toA) ∧
    s.twoRunAverage U κ (w.cast toA) = s.twoRunAverage U' κ (w.cast toA) := by
  have hn (z) (hz : dinf z (up (hS A) A.mT (A.k + 1) 0 w) ≤ 3 * hS A + 1) :
      z ∈ plusCollar s X := by
    refine mem_plusCollar_near (s := s) hy z
      ((dinf_triangle _ (up (hS A) A.mT (A.k + 1) 0 w) _).trans ?_)
    exact (add_le_add hz ((dinf_up_le (Nat.succ_pos A.k) w y).trans
      (Nat.mul_le_mul_left _ hw))).trans (by omega)
  exact ⟨firstMovedField_congr_of_near (y := w) hU hZ hn (aC s.fine) κ,
    firstAverage_congr_of_near (y := w) hU hn κ⟩

/-- The two curvatures compared in `eq:moved-image-two-form` read only the collar.
This allows extension to global real fields before the comparison. -/
private theorem realPull_congr_near (hG : G.LieInput)
    {U' : Config N (Fine s.fine)} {Z Z' : Form1 N (Fine s.fine)}
    (hU : EqOnBondsIn (plusCollar s X) U U') (hZ : EqOnBondsIn (plusCollar s X) Z Z')
    {y : Site Coarse} (hy : ∃ x ∈ fineSet A X, dinf (y.cast toA) x ≤ 1) (μ ν : Fin 4) :
    (s.realPull hG U Z).K μ ν (y.cast toA) =
      Q2step (hS A) A.mT (A.k + 1) 0 U' (s.realForms hG U' Z').K μ ν y ∧
    curv (aC A) hG ((s.realPull hG U Z).cfg (s.twoRunAverage U)) μ ν (y.cast toA) =
      curv (aC A) hG ((s.realPull hG U' Z').cfg (s.twoRunAverage U')) μ ν (y.cast toA) := by
  have hc := mem_plusCollar_near (s := s) hy
  constructor
  · refine (Form2.cast_apply_cast toA
      (Q2step (hS A) A.mT (A.k + 1) 0 U (s.realForms hG U Z).K) μ ν y).trans ?_
    refine (Q2step_congr_of_dinf_le (y := y) hU
      (fun z hz ↦ hc z (hz.trans (by omega))) rfl).trans ?_
    refine Q2step_apply_congr U' fun w hw ↦ curv_congr_in _ hG
      (eqOnBondsIn_iff_eqOnBondsOf.1 (hU.expMul_of_eqOnBondsIn (aC s.fine) hZ)) ?_
    exact plaqIn_plusCollar_of_offset hy hw μ ν
  · refine curv_congr_in _ hG (F := {x | dinf x (y.cast toA) ≤ 2}) ?_ ?_
    · intro κ x hx
      obtain ⟨w, rfl⟩ := Site.cast_surjective toA x
      obtain ⟨hB, hV⟩ := average_congr_near hU hZ hy ((dinf_cast toA w y).symm.trans_le hx.1) κ
      exact congrArg₂ (fun B V ↦ expU ((Complex.I * aC A) • B) * V) hB hV
    · have hd : dinf (y.cast toA) (y.cast toA) ≤ 0 := by simp
      exact ⟨hd.trans (by decide), (WalkFamilies.dinf_add_succ hd).trans (by decide),
        (WalkFamilies.dinf_add_succ hd).trans (by decide),
        WalkFamilies.dinf_add_succ (WalkFamilies.dinf_add_succ hd)⟩

omit [NeZero N] in
/-- The plaquette and field hypotheses of the local curvature comparison hold within
`3h + 1` steps of the lifted site, for any extensions agreeing on the collar. -/
private theorem curvature_data_near (h : IsRegularAverageSetting G s j X U αr)
    {U' : Config N (Fine s.fine)} {Z Z' : Form1 N (Fine s.fine)}
    (hU : EqOnBondsIn (plusCollar s X) U U') (hZ : EqOnBondsIn (plusCollar s X) Z Z')
    (hR : RealFieldNumbersOn G s.fine (plusDomain A X) (j + 1) U ρ Z)
    {y : Site Coarse} (hy : ∃ x ∈ fineSet A X, dinf (y.cast toA) x ≤ 1)
    (κ ι : Fin 4) (z : Site (Fine s.fine))
    (hz : dinf z (up (hS A) A.mT (A.k + 1) 0 y) ≤ 3 * hS A + 1) :
    hs ((plaq U' κ ι z : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        2 * (αr + ρ) * (a0 s.fine / sp A.L A.k j) ^ 2 ∧
    sp A.L A.k j * ‖Z' κ z‖ + sp A.L A.k j ^ 2 * ‖Dfw (aC s.fine) U' ι (Z' κ) z‖ ≤
      2 * (αr + ρ) := by
  have hc := mem_plusCollar_near (s := s) hy
  have hp : PlaqIn (↑(plusCollar s X)) κ ι z :=
    ⟨hc _ (by omega), hc _ ((WalkFamilies.dinf_add_succ hz).trans (by omega)),
      hc _ ((WalkFamilies.dinf_add_succ hz).trans (by omega)),
      hc _ ((WalkFamilies.dinf_add_succ (WalkFamilies.dinf_add_succ hz)).trans (by omega))⟩
  have hp' := plaqIn_mono s.fine plusCollar_subset hp
  have ha := h.nonneg
  have hρ := hR.nonneg
  have h₁ := hR.sup
  have h₂ := hR.grad
  rw [sp_fine_succ] at h₁ h₂
  constructor
  · rw [← plaq_congr_of_plaqIn (eqOnBondsIn_iff_eqOnBondsOf.1 hU) hp]
    refine (h.plaqBoundHS κ ι z hp').trans ?_
    rw [← s.curvature_eq]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · have ht := (Lattices.sp_pos (k := A.k) A.Lpos j).le
    have hD : ‖Dfw (aC s.fine) U ι (Z κ) z‖ ≤ supGradOn s.fine (plusDomain A X) U Z :=
      le_supOn (P := fun q : Fin 4 × Fin 4 × Site _ ↦
        PlaqIn (fineSet s.fine (plusDomain A X)) q.1 q.2.1 q.2.2)
        (f := fun q ↦ ‖gradU (aC s.fine) U Z (q.1, q.2.1) q.2.2‖)
        (a := (ι, κ, z)) hp'.swap
    have he := eqOnBondsIn_iff_eqOnBondsOf.1 hZ
    rw [Dfw, ← he κ z ⟨hp.1, hp.2.1⟩, ← he κ _ ⟨hp.2.2.1, hp.swap.2.2.2⟩,
      ← eqOnBondsIn_iff_eqOnBondsOf.1 hU ι z ⟨hp.1, hp.2.2.1⟩]
    refine (add_le_add ((mul_le_mul_of_nonneg_left
      (norm_le_sup1On s.fine Z ⟨hp'.1, hp'.2.1⟩) ht).trans h₁)
      ((mul_le_mul_of_nonneg_left hD (sq_nonneg _)).trans h₂)).trans (by linarith)

omit [NeZero N] in
/-- The configuration of run B and a real form on `X⁺` agree on the collar with a gauge field
and a form with values in `𝔤` on the whole torus. -/
private theorem exists_extension (h : IsRegularAverageSetting G s j X U αr)
    {Z : Form1 N (Fine s.fine)}
    (hZ : ∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X)) μ, Z μ x ∈ G.lie) :
    ∃ (V : Config N (Fine s.fine)) (ξ : Form1 N (Fine s.fine)), IsGField G V ∧
      (∀ κ z, ξ κ z ∈ G.lie) ∧ EqOnBondsIn (plusCollar s X) U V ∧
        EqOnBondsIn (plusCollar s X) Z ξ := by
  obtain ⟨V, hU, hV⟩ := h.exists_isRegularAverage
  refine ⟨V, fun κ z ↦ if (κ, z) ∈ bondsIn (plusCollar s X) then Z κ z else 0, hV.isGField,
    fun κ z ↦ ?_, hU, fun b hb ↦ (ite_eq_left hb).symm⟩
  dsimp only
  split
  · rename_i hb
    exact hZ _ _ ⟨plusCollar_subset (mem_bondsIn.1 hb).1, plusCollar_subset (mem_bondsIn.1 hb).2⟩
  · exact G.zero_mem_lie

/-- The average `Q^{(2)}_1(U)F(e^{iaZ}U)` in `K^δ` of Supplement `lem:moved-image` has its values
in `𝔤` at the sites within one step of `X`, if `Z` has on `X⁺`. -/
theorem realPull_K_mem_lie (h : IsRegularAverageSetting G s j X U αr) (hG : G.LieInput)
    {Z : Form1 N (Fine s.fine)}
    (hZ : ∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X)) μ, Z μ x ∈ G.lie)
    {x : Site (Fine A)} (hx : ∃ x' ∈ fineSet A X, dinf x x' ≤ 1) (μ ν : Fin 4) :
    (s.realPull hG U Z).K μ ν x ∈ G.lie := by
  obtain ⟨y, rfl⟩ := Site.cast_surjective toA x
  exact h.firstQ2_mem_of_near (E := G.lieSubmodule hG) (fun _ hW _ ↦ GaugeGroup.Ad_mem_lie hW)
    (fun z hz ↦ curv_mem_lie_of_plaqIn hG (a0 s.fine)
      (fun κ w hw ↦ G.carrier.mul_mem ((hZ κ w hw).2 _) (h.mem_carrier κ w hw)) hz)
    (mem_plusCollar_near hx)

/-- **The average and the moved field near `X`** (Supplement `lem:moved-image`, the third bound of
`eq:moved-image-coefficients` and the real values): at the bonds of a plaquette of run A whose
first corner is within one step of `X`, `M(U)` has its values in `G` and `Y_U(Z)` in `𝔤`, and
`a_j ‖Y_U(Z)‖ ≤ C (αr + ρ)` at the bond from the first corner. -/
theorem exists_realPull_values_near (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 28 ≤ L) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {A : SeqDom} (s : A.IsLocalShift), A.L = L →
      ∀ {j : ℕ} {X : Set (Tor (ellT A.L A.mT))} {U : Config N (Fine s.fine)}
        {αr ρ : ℝ}, IsRegularAverageSetting G s j X U αr → αr + ρ ≤ c →
      ∀ Z : Form1 N (Fine s.fine),
      RealFieldNumbersOn G s.fine (plusDomain A X) (j + 1) U ρ Z →
      ∀ μ ν x, μ ≠ ν → (∃ x' ∈ fineSet A X, dinf x x' ≤ 1) →
        (∀ κ z, PlaqBond μ ν x κ z →
          s.twoRunAverage U κ z ∈ G.carrier ∧ (s.realPull hG U Z).A κ z ∈ G.lie) ∧
        sp A.L A.k j * ‖(s.realPull hG U Z).A μ x‖ ≤ C * (αr + ρ) := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_firstMovedField_values hG hGc ((L - 1) / 2) (by omega)
  refine ⟨c / 2, 2 * C, by positivity, by positivity, ?_⟩
  rintro A s rfl j X U αr ρ h hr Z hZ μ ν x hμν hx
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS A) A.mT A.k 0) x
  obtain ⟨V, ξ, hV, hξ, hU, he⟩ := exists_extension h hZ.mem
  have hdata := curvature_data_near h hU he hZ hx
  have hr₀ : 0 ≤ 2 * (αr + ρ) := by linarith [h.nonneg, hZ.nonneg]
  have h₀ : ((2 * hS A + 1 : ℕ) : ℝ) * a0 s.fine ≤ sp A.L A.k j := by
    rw [← L_eq A, L_mul_a0_fine]
    exact a0_le_sp j
  have hp := H (m := A.mT) (k := A.k) (A.one_le_mT.trans (Nat.le_add_right _ _)) V hV ξ hξ
    (a0_pos s.fine) h₀ hr₀ (by linarith) y μ ν hμν
    (fun i l z hz ↦ (hdata i l z hz).1) (fun i l z hz ↦ (hdata i l z hz).2)
  constructor
  · intro κ z hz
    obtain ⟨w, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS A) A.mT A.k 0) z
    have hz' : PlaqBond μ ν y κ w := by
      simpa only [PlaqBond, ← Site.cast_add_unit, (Site.cast_injective _).eq_iff] using hz
    have hy : dinf y y ≤ 0 := by simp
    have hw : dinf w y ≤ 2 := by
      rcases hz' with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hy.trans (by decide)
      · exact (WalkFamilies.dinf_add_succ hy).trans (by decide)
      · exact (WalkFamilies.dinf_add_succ hy).trans (by decide)
      · exact hy.trans (by decide)
    obtain ⟨hB, hM⟩ := average_congr_near hU he hx hw κ
    exact ⟨Set.mem_of_eq_of_mem hM (hp.1 κ w hz').1, Set.mem_of_eq_of_mem hB (hp.1 κ w hz').2⟩
  · have hB := (average_congr_near hU he hx (by simp : dinf y y ≤ 2) μ).1
    exact (congrArg (fun W ↦ sp A.L A.k j * ‖W‖) hB).trans_le (hp.2.trans_eq (by ring))

/-- Supplement `eq:moved-image-two-form` and the curvature bound in `lem:moved-image` for
one field, including the outer layer. The error is quadratic in `αr + ρ`. -/
theorem exists_realPull_curvature_le (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 28 ≤ L) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {A : SeqDom} (s : A.IsLocalShift), A.L = L →
      ∀ {j : ℕ} {X : Set (Tor (ellT A.L A.mT))} {U : Config N (Fine s.fine)}
        {αr ρ : ℝ}, IsRegularAverageSetting G s j X U αr → αr + ρ ≤ c →
      ∀ Z : Form1 N (Fine s.fine),
      RealFieldNumbersOn G s.fine (plusDomain A X) (j + 1) U ρ Z →
      ∀ μ ν x, μ ≠ ν → (∃ x' ∈ fineSet A X, dinf x x' ≤ 1) →
        sp A.L A.k j ^ 2 * ‖(s.realPull hG U Z).K μ ν x -
          curv (aC A) hG ((s.realPull hG U Z).cfg (s.twoRunAverage U)) μ ν x‖ ≤
            C * (αr + ρ) ^ 2 * (a0 A / sp A.L A.k j) ∧
        sp A.L A.k j ^ 2 *
          ‖curv (aC A) hG ((s.realPull hG U Z).cfg (s.twoRunAverage U)) μ ν x‖ ≤
            C * (αr + ρ) := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_sq_mul_norm_curv_firstMovedField_sub_Q2step_le
    hG hGc ((L - 1) / 2) (by omega)
  refine ⟨min (c / 2) (1 / 2), 4 * C + 10 * Real.sqrt N, by positivity, by positivity, ?_⟩
  rintro A s rfl j X U αr ρ h hr Z hZ μ ν x hμν hx
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS A) A.mT A.k 0) x
  obtain ⟨V, ξ, hV, hξ, hU, he⟩ := exists_extension h hZ.mem
  obtain ⟨heK, heF⟩ := realPull_congr_near hG hU he hx μ ν
  rw [heK, heF, norm_sub_rev]
  have hdata := curvature_data_near h hU he hZ hx
  have hρ := hZ.nonneg
  have hα := h.nonneg
  have ha := a0_pos s.fine
  have ht := Lattices.sp_pos (k := A.k) A.Lpos j
  have hq := (div_le_one ht).2 (a0_le_sp j)
  have h₀ : ((2 * hS A + 1 : ℕ) : ℝ) * a0 s.fine = a0 A := by
    rw [← L_eq A, L_mul_a0_fine]
  have hr' := le_min_iff.1 hr
  have hr₁ : 2 * (αr + ρ) ≤ 1 := by linarith
  have hp := H (m := A.mT) (k := A.k)
    (A.one_le_mT.trans (Nat.le_add_right _ _)) V hV ξ hξ ha
    (h₀.trans_le (a0_le_sp j)) (by positivity : 0 ≤ 2 * (αr + ρ)) (by linarith) y μ ν
    (fun i l z hz ↦ (hdata i l z hz).1) (fun i l z hz ↦ (hdata i l z hz).2)
  rw [show ((2 * ((A.L - 1) / 2) + 1 : ℕ) : ℝ) * a0 s.fine = a0 A from h₀] at hp
  have hcmp := hp.trans_eq (show C * (2 * (αr + ρ)) ^ 2 * (a0 A / sp A.L A.k j) =
    4 * C * (αr + ρ) ^ 2 * (a0 A / sp A.L A.k j) by ring)
  constructor
  · exact hcmp.trans (by have := a0_pos A; gcongr; exact le_add_of_nonneg_right (by positivity))
  let R := {z | dinf z (up (hS A) A.mT (A.k + 1) 0 y) ≤ 3 * hS A + 1}
  have hP := plaqBoundHS_expMul (R := R) hV hξ ha ht hr₁
    (fun i l z hz ↦ (hdata i l z hz).1) (fun i l z hz ↦ (hdata i l z hz).2)
  have hW : IsGField G (expMul (aC s.fine) ξ V) :=
    fun i z ↦ G.carrier.mul_mem ((hξ i z).2 _) (hV i z)
  have hQ : sp A.L A.k j ^ 2 *
      ‖Q2step (hS A) A.mT (A.k + 1) 0 V (s.realForms hG V ξ).K μ ν y‖ ≤
      10 * Real.sqrt N * (αr + ρ) := by
    rw [← le_div_iff₀' (by positivity)]
    refine norm_Q2step_apply_le hV.gauge hμν (by positivity) fun z hz ↦
      (norm_curv_le_hs _ hG hW.gauge μ ν z).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
    have hbox : boxR (up (hS A) A.mT (A.k + 1) 0 y) (loD (hS A)) (hiD (hS A) μ ν) ⊆ R :=
      fun _ hw ↦ dinf_le_of_rep_le (by omega)
        (rep_le_of_mem_boxR_hiD (h := hS A)
          (four_mul_hS_add_two_le_nn s.fine A.k.succ_pos) hw)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hP.mono hbox le_rfl μ ν z hz) (by positivity)) (by positivity)).trans_eq ?_
    field_simp
    ring
  rw [add_mul]
  have hsmall : (αr + ρ) ^ 2 ≤ αr + ρ := by nlinarith
  refine (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _
    (Q2step (hS A) A.mT (A.k + 1) 0 V (s.realForms hG V ξ).K μ ν y)) (sq_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add (hcmp.trans ((mul_le_of_le_one_right (by positivity) hq).trans
    (mul_le_mul_of_nonneg_left hsmall (by positivity)))) hQ

omit [NeZero N] in
/-- A two-form with small supremum has a Hölder bound at the cost of the inverse
spacing to the Hölder power, as in the conclusion of Supplement `lem:moved-image`. -/
theorem divergence_curvature_error (hG : G.LieInput) (hj : j ≤ A.k)
    {V : Config N (Fine A)} (hV : ∀ b ∈ bondsIn (finFine A X), V b.1 b.2 ∈ G.carrier)
    {K : Form2 N (Fine A)} {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 ≤ β)
    (hm : ∀ μ ν x, x ∈ fineSet A X → K μ ν x ∈ G.lieC)
    (ha : ∀ μ ν x, x ∈ fineSet A X → K ν μ x = -K μ ν x)
    (hk : ∀ μ ν x, μ ≠ ν → x ∈ fineSet A X →
      sp A.L A.k j ^ 2 * ‖K μ ν x‖ ≤ B * (a0 A / sp A.L A.k j)) :
    DivergenceFormsOn A hG β X V j (2 * B * (a0 A / sp A.L A.k j) ^ (1 - β))
      (Ds2 (aC A) V K) K 0 0 := by
  have ht := Lattices.sp_pos (k := A.k) A.Lpos j
  have h₀ := a0_pos A
  set q := a0 A / sp A.L A.k j
  have hq : 0 ≤ q := by positivity
  have hγ : 0 ≤ 2 * B * q ^ (1 - β) := by positivity
  have hd : q ≤ q ^ (1 - β) := by
    rw [← A.a0_div_sp_mul_rpow]
    exact le_mul_of_one_le_right hq (Real.one_le_rpow
      (one_le_pow₀ (by exact_mod_cast A.Lpos)) hβ)
  have hb (μ ν x) (hx : x ∈ fineSet A X) :
      ‖K μ ν x‖ ≤ B * q / sp A.L A.k j ^ 2 := by
    rcases eq_or_ne μ ν with rfl | hne
    · have hz : K μ μ x = 0 := by
        ext i l
        exact neg_eq_self.mp (congrArg (fun M ↦ M i l) (ha μ μ x hx).symm)
      rw [hz, norm_zero]
      positivity
    exact (le_div_iff₀' (by positivity)).2 (hk μ ν x hne hx)
  refine
    { K_mem := fun μ ν x _ hx ↦ hm μ ν x hx.1
      K_skew := fun μ ν x _ hx ↦ ha μ ν x hx.1
      ψ_mem := fun _ _ ↦ (G.lieCSubmodule hG).zero_mem
      p_mem := fun _ _ _ ↦ (G.lieCSubmodule hG).zero_mem
      eq := by simp [D0_zero]
      ψ_sup := by rw [sup0On_zero, mul_zero]; exact hγ
      ψ_holder := by rw [holder0On_zero, mul_zero]; exact hγ
      p_sup := ?_
      K_sup := ?_
      K_holder := ?_ }
  · rw [← le_div_iff₀' (by positivity)]
    refine (supOn_le_iff (by positivity)).2 fun ⟨μ, ν, x⟩ hx ↦ (hb μ ν x hx.2.1).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul (by linarith) hd hq (by positivity))
      (by positivity)
  · have hn : 4 * A.L ^ j < Fine A :=
      (four_mul_pow_lt_coarse hj).trans_eq toA
    have H := HolderBoundOn.of_norm_le_on_cells (U := V) (X := finFine A X)
      (fun b h ↦ G.unitary _ (hV b h)) hn
      (cell := fun i : Fin 4 × Fin 4 ↦ (squareOffsets i.1 i.2 : Set (Fin 4 → ℤ)))
      (fun _ ↦ by simp [squareOffsets]) (f := fun i ↦ K i.1 i.2)
      (by positivity : 0 ≤ B * q / sp A.L A.k j ^ 2) hβ fun i x hx ↦
        hb _ _ _ (mem_finFine.1 (by simpa only [ofs_zero] using hx 0 (by simp [squareOffsets])))
    have hle : holder2On A X j V β K ≤
        2 * (B * q / sp A.L A.k j ^ 2) * ((A.L ^ j : ℕ) : ℝ) ^ β :=
      H.holderNormOn_le (S := A) (X' := X) (fun _ hx ↦ mem_finFine.2 hx)
        (fun _ ↦ squareOffsets_nonempty _ _) (fun _ ↦ by simp [squareOffsets])
        (by positivity) fun _ _ _ hp ↦ hp.2
    refine (mul_le_mul_of_nonneg_left hle (sq_nonneg _)).trans_eq ?_
    rw [Nat.cast_pow, ← A.a0_div_sp_mul_rpow]
    unfold q
    field_simp
  · rw [← le_div_iff₀' (by positivity)]
    refine (supOn_le_iff (by positivity)).2 fun _ _ ↦ ?_
    simp only [Pi.zero_apply, norm_zero]
    positivity

end Lattices.SeqDom.IsLocalShift

end CoreLean
