module

public import CoreLean.WilsonLoop.Core.CellNear

/-!
# The affine terms beyond the near cutoff

Core `lem:cell-smooth`, "The quadratic part". The affine direction may be too
large for Taylor expansion at its endpoint. Cauchy's estimate at the origin
still bounds the quadratic term. Two spare powers of the diameter give the
gain in the scale ratio while keeping the exponential weight of each domain.

## Main definitions

`cellOmittedConst` is the uniform coefficient of the quadratic tail.

## Main statements

`RegularFamily.IsRegular.norm_cellJet_omitted_le` bounds a jet beyond the cutoff.
-/

@[expose] public section

open Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField

private theorem norm_half_chart_le {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {f : W → ℂ} {B : ℝ}
    (hf : ContDiffAt ℂ 2 f 0) (T : V →L[ℂ] W) (ha : AnalyticOnNhd ℂ (f ∘ T) (ball 0 1))
    (hb : ∀ x ∈ ball 0 1, ‖f (T x)‖ ≤ B) (p : V) :
    ‖(2 : ℂ)⁻¹ • fderiv ℂ (fderiv ℂ f) 0 (T p) (T p)‖ ≤ 2 * B * ‖p‖ ^ 2 := by
  let D := fderiv ℂ (fderiv ℂ (f ∘ T)) 0
  have hf' : ContDiffAt ℂ 2 f (T 0) := by rwa [map_zero]
  have he : D p p = fderiv ℂ (fderiv ℂ f) 0 (T p) (T p) := by
    simpa only [D, Function.comp_def, map_zero] using T.fderiv_fderiv_comp_right_apply hf' p p
  have hd : ‖D‖ ≤ 4 * B := by
    have h : (1 : ℝ) = 2 * (1 / 2) := by norm_num
    have ha' : AnalyticOnNhd ℂ (f ∘ T) (ball 0 (2 * (1 / 2))) := by rwa [← h]
    exact (ha'.norm_fderiv_fderiv_le_of_ball (by norm_num) (by rwa [← h])).trans_eq (by ring)
  rw [← he, norm_smul, norm_inv, show ‖(2 : ℂ)‖ = 2 by norm_num]
  calc
    _ ≤ (2 : ℝ)⁻¹ * (4 * B * ‖p‖ * ‖p‖) :=
      mul_le_mul_of_nonneg_left ((D.le_opNorm₂ p p).trans (by gcongr)) (by norm_num)
    _ = _ := by ring

/-- Uniform constant for the quadratic terms outside the near sum. -/
def cellOmittedConst (L : ℕ) (δ : ℝ) : ℝ :=
  2 * (20000000 * 8 / δ) ^ 2 * (8 * L)

/-- The coefficient of the quadratic tail in Core `lem:cell-smooth`. -/
theorem cellOmittedConst_eq (L : ℕ) (δ : ℝ) :
    cellOmittedConst L δ = 2 * (20000000 * 8 / δ) ^ 2 * (8 * L) := rfl

/-- Nonnegativity of the quadratic tail constant in Core `lem:cell-smooth`. -/
theorem cellOmittedConst_nonneg (L : ℕ) (δ : ℝ) : 0 ≤ cellOmittedConst L δ := by
  rw [cellOmittedConst_eq]
  positivity

private theorem omitted_le {L m : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m) {d M β t B δ : ℝ}
    (hd : ((L ^ (m - 1) / 8 : ℕ) : ℝ) < d) (hM : 1 ≤ M) (hβ : β ≤ 1)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hB : 0 ≤ B) :
    2 * B * (cellFirstSize (8 * (d + 2) * M) ((L : ℝ) ^ m)⁻¹ t / δ) ^ 2 ≤
      cellOmittedConst L δ * B * M ^ 4 * ((L : ℝ) ^ m)⁻¹ ^ (4 + β) * (d + 2) ^ 4 := by
  have ht' : t ^ 2 ≤ 1 := pow_le_one₀ ht.1.le ht.2
  calc
    _ = 2 * (20000000 * 8 / δ) ^ 2 * B * (((d + 2) * M) ^ 2 * ((L : ℝ) ^ m)⁻¹ ^ 4)
        * t ^ 2 := by rw [cellFirstSize_eq]; ring
    _ ≤ 2 * (20000000 * 8 / δ) ^ 2 * B *
        (8 * L * ((d + 2) * M) ^ 4 * ((L : ℝ) ^ m)⁻¹ ^ (4 + β)) * 1 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (cell_omitted_factor_le hL hm hd hM hβ) (by positivity)) ht' (by positivity) (by positivity)
    _ = _ := by rw [cellOmittedConst_eq]; ring

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {C : CubeSystem} {P : PairSpaceParams N C G}
    {P₀ : DerivedConstants P.setting.hG C.L} {j m : ℕ} {hj : j ≤ C.k}
    {E : RegularFamily N (C.pi j hj) (C.cells j hj)} {α₀ α₁ E₀ κ δ t β : ℝ}

/-- Core `lem:cell-smooth`. The half derivative of an omitted domain inside
the energy box, with the same powers and exponential as on the near domains. -/
theorem RegularFamily.IsRegular.norm_cellJet_omitted_le
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hsimple : G.IsSimple) (hL : 28 ≤ C.L) (hP₀ : P₀.Good)
    (hP : P.setting.consts.SameNumbers P₀) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hδ : 0 < δ) (hm : IsCellRadius P j α₀ α₁ δ) (hE₀ : 0 ≤ E₀)
    (hn : 12 ≤ C.size) (hm' : 1 ≤ m) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hβ : β ≤ 1)
    {b : (C.pi j hj).Idx} {X : Finset (C.pi j hj).Idx} (hX : X ∈ Cubes.domains (C.pi j hj).num)
    (hb : b ∈ X) (hd : ((C.L ^ (m - 1) / 8 : ℕ) : ℝ) < (C.pi j hj).linSize X)
    (hQ : (C.pi j hj).unionSites X ⊆ siteBox ((C.pi j hj).centre b) (C.size / 4))
    {z : (C.cells j hj).Idx} (hz : z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X))
    {F : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ} (hF : ∀ μ ν, F μ ν ∈ G.lieC)
    (hf : ∀ μ ν, C.spacing j ^ 2 * ‖F μ ν‖ ≤ 32832 * ((C.L : ℝ) ^ m)⁻¹ ^ 2 * t) :
    ‖E.cellJet (C.spacing 0) P.setting.hG ((C.pi j hj).centre b) F z X‖ ≤
      cellOmittedConst C.L δ * E₀ * (C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β) *
        Real.exp (-κ * (C.pi j hj).linSize X) * ((C.pi j hj).linSize X + 2) ^ 4 := by
  let d := (C.pi j hj).linSize X
  have hd₀ : 0 ≤ d := CubeGrid.linSize_nonneg _
  have hM : 1 ≤ (C.M : ℝ) := by exact_mod_cast Nat.one_le_pow C.eM C.L C.L_pos
  have hD : 1 ≤ 8 * (d + 2) * C.M := one_le_mul_of_one_le_of_one_le (by linarith) hM
  have hdist := CubeGrid.unionSites_subset_siteBox_centre (Cubes.mem_domains.mp hX)
    (Nat.le_ceil d) hb
  obtain ⟨V, hV, hv, hJ⟩ := exists_affine_cellSize (S := C.toScales) P.setting.hG hn hQ
    (fun _ hx ↦ cell_dist_le (cell_radius_le hj hd₀) (hdist hx)) hD ht.1.le P.βd hF hf
  have hr : 0 < cellFirstSize (8 * (d + 2) * C.M) ((C.L : ℝ) ^ m)⁻¹ t :=
    cellFirstSize_pos (zero_lt_one.trans_le hD) (by have := C.L_pos; positivity) ht.1
  obtain ⟨T, p, _, _, hT, hp, -, -, hp', -⟩ := hV.exists_chart hV hV hr hr hδ
  have ha := hE.analyticOnNhd_pairTerm_chart hX hz T (fun v h ↦ hm (hT v h))
  have hc := (hE.pairTerm_ward hsimple hL hP₀ rfl hP hα₀ hα₁ hX hz).1
  rw [cellJet, hE.iteratedDeriv_affine_eq hsimple hL hP₀ hP hα₀ hα₁ hX hz hn hQ hF V hv hJ,
    ← hp]
  refine (norm_half_chart_le hc.contDiffAt T ha
    (fun v h ↦ hE.norm_le _ hX _ hz _ (hm (hT v h))) p).trans ?_
  rw [hp']
  exact (omitted_le C.L_pos hm' hd hM hβ ht (δ := δ)
    (mul_nonneg hE₀ (Real.exp_pos _).le)).trans_eq (by ring)

end CoreLean.WilsonLoop
