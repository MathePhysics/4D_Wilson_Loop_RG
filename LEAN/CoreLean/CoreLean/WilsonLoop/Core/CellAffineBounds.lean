module

public import CoreLean.WilsonLoop.Core.CellAffine
public import CoreLean.WilsonLoop.Core.CellEnergyPolarisation

/-!
# The affine bounds at a smooth pair

Core `lem:cell-smooth`, "The quadratic part". Apply the polarisation identity
to the curvature of the transformed field at the centre of the cell.

## Main statements

`IsSmoothPairRep.exists_real_cellCurvatures` supplies four bounded real curvatures.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.IsSmoothPairRep

open Blocks RetainedSmallField

variable {N R : ℕ} [NeZero N] {G : GaugeGroup N} {j : ℕ} {βd h t β' : ℝ}

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier] {C : CubeSystem}
    {P : PairSpaceParams N C G} {P₀ : DerivedConstants P.setting.hG C.L}
    {hj : j ≤ C.k} {E : RegularFamily N (C.pi j hj) (C.cells j hj)} {α₀ α₁ E₀ κ : ℝ}

/-- Core `lem:cell-smooth`. The four real curvatures needed for `lem:cell-energy`
at a smooth pair have a common bound in units of the scale spacing squared. -/
theorem exists_real_cellCurvatures {o : Site C.size} {q : PairOn N (siteBox o R)}
    {u : Site C.size → G.carrier} {A : Form1 N C.size} {F : SecondEntryForms N C.size}
    (H : IsSmoothPairRep j βd h t β' q u A F)
    (hr : 2 ≤ R) (hR : 2 * (4 * R + 1) < C.size)
    (hh : h ∈ Set.Ioc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (he : h * t ≤ 1 / 1024)
    (hs : (4 * R : ℝ) / C.L ^ j * (h * t) ≤ 1 / 512)
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (β : ℝ) (Q S : Finset (Site C.size)) :
    ∃ (W : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) (f : ℝ),
      (∀ i μ ν, W i μ ν ∈ G.lie) ∧ (∀ i μ ν, W i ν μ = -W i μ ν) ∧
      (∀ i μ ν, ‖W i μ ν‖ ≤ f) ∧ C.spacing j ^ 2 * f ≤ 65664 * h ^ 2 * t ∧
      ‖E.cellEnergy (C.spacing 0) P.setting.hG β Q S o
        (cellCurvature (C.spacing 0) o (cellGaugeForm (C.spacing 0) o A))‖ ≤
        ∑ i, ‖E.cellEnergy (C.spacing 0) P.setting.hG β Q S o (W i)‖ := by
  let B := cellGaugeForm (C.spacing 0) o A
  have hm : ∀ b ∈ bondsIn (siteBox o R), B b.1 b.2 ∈ G.lieC :=
    fun b hb ↦ H.cellGaugeForm_mem P.setting.hG hr hh.1.le ht.1 he hs hb
  have hF := (cellAffine_mem P.setting.hG hr hm (C.spacing 0)).2.2
  have hj₀ := sq_pos_of_pos (C.spacing_pos j)
  have hn (μ ν : Fin 4) : ‖cellCurvature (C.spacing 0) o B μ ν‖ ≤
      32832 * h ^ 2 * t / C.spacing j ^ 2 :=
    (le_div_iff₀' hj₀).mpr (H.norm_cellCurvature_le hr hR hh ht he hs μ ν)
  obtain ⟨W, hw, ha, hb, hc⟩ :=
    hE.exists_norm_cellEnergy_le_sum hP₀ hP hL hα₀ hα₁ β Q S o hF
      (cellCurvature_antisymm _ _ _) hn
  refine ⟨W, _, hw, ha, hb, ?_, hc⟩
  rw [mul_left_comm, mul_div_cancel₀ _ hj₀.ne']
  exact le_of_eq (by ring)

end CoreLean.WilsonLoop.IsSmoothPairRep
