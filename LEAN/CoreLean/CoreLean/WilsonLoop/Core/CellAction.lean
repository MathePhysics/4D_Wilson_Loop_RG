module

public import CoreLean.WilsonLoop.Core.CellNear

/-!
# The action in the cell comparison

Use `actionFamily` for the Taylor comparison in Core `lem:cell-smooth`.
The action reads the cubes touching the cell. Its error can be charged to
the singleton in the sum, whose linear size is zero.

## Main definitions

`RegularFamily.cellAction` represents the weighted plaquette action as a regular family.

## Main statements

`CellTaylorAt.action` applies the Taylor bound to the action.
`RegularFamily.IsRegular.half_cellEnergy_eq` collects the quadratic terms.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField

variable {n N : ℕ} [NeZero n] {π c : CubeGrid n} {G : GaugeGroup N}
    {b : π.Idx} {z : c.Idx}

/-- A single cube has linear size zero (Core `lem:cell-smooth`). -/
theorem CubeGrid.linSize_singleton (b : π.Idx) : π.linSize {b} = 0 :=
  le_antisymm ((linSize_le_card_sub_one (Cubes.isConn_singleton b)).trans (by simp))
    (linSize_nonneg _)

/-- Enlarging a cell retains its base points (Core `lem:cell-smooth`). -/
theorem CubeGrid.pointsIn_enlarge (hz : z ∈ c.pointsIn (π.sites b)) :
    z ∈ c.pointsIn (π.unionSites (Cubes.enlarge {b})) :=
  mem_pointsIn.mpr (mem_unionSites.mpr (by
    rw [mem_sites.mp (mem_pointsIn.mp hz)]
    exact Cubes.subset_enlarge _ (mem_singleton_self _)))

namespace RegularFamily

/-- The action with the coefficient of the family, as a regular term. -/
def cellAction (N : ℕ) (π c : CubeGrid n) (β : ℝ) : RegularFamily N π c :=
  (β : ℂ) • actionFamily N π c

/-- The action on the touching cubes agrees with the action of every
extension of the configuration, by support of the base-point weight. -/
theorem cellAction_eq (hπ : c.side ≤ π.side) (hz : z ∈ c.pointsIn (π.sites b)) (β : ℝ)
    (q : PairOn N (π.unionSites (Cubes.enlarge {b}))) (U : Config N n)
    (hu : ∀ i : bondsIn (π.unionSites (Cubes.enlarge {b})), q.U i = U i.1.1 i.1.2) :
    cellAction N π c β (Cubes.enlarge {b}) q z = (β : ℂ) * weightedAction (c.hat z) U := by
  have he := CubeGrid.mem_sites.mp (CubeGrid.mem_pointsIn.mp hz)
  rw [cellAction, smul_apply, actionFamily_apply, he, ite_eq_left rfl, smul_eq_mul]
  apply congrArg ((β : ℂ) * ·)
  refine weightedAction_congr_of_bondsIn (X := π.unionSites (Cubes.enlarge {b}))
    (fun i hi ↦ ?_) fun x hx μ ν hμν ↦ ?_
  · rw [PairOn.toConfig_of_mem _ hi]
    exact hu ⟨i, hi⟩
  · rw [← he]
    exact CubeGrid.plaqCorners_subset_of_hat_ne_zero hπ hx hμν

variable [NeZero N] {C : CubeSystem} {j : ℕ} {hj : j ≤ C.k}
    {P : PairSpaceParams N C G} {α₀ α₁ β : ℝ}

/-- The weighted action has bound `24 |β|` on the smaller pair space, uniformly
in the volume. No exponential is needed for this single term. -/
theorem isRegular_cellAction (hα : Real.sqrt N * α₀ ≤ 1 / 2) (β : ℝ) :
    (cellAction N (C.pi j hj) (C.cells j hj) β).IsRegular G
      (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) (|β| * 24) 0 := by
  have hπ := Nat.le_of_dvd (C.pi j hj).side_pos (CubeSystem.cells_side_dvd_pi hj)
  have h : (actionFamily N (C.pi j hj) (C.cells j hj)).IsRegular G
      (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀)
      (96 * (1 / 2) ^ 2 * Real.exp (80 * 0)) 0 := by
    refine isRegular_actionFamily hπ le_rfl le_rfl ?_
    intro X q hq x μ ν hμν hx
    have hp := norm_plaq_sub_one_le_of_mem_pairSpace hq hμν.ne hx
    rw [← Nat.cast_pow] at hp
    exact hp.trans (div_le_div_of_nonneg_right hα (by positivity))
  norm_num at h
  simpa [cellAction] using h.smul (β : ℂ)

end RegularFamily

open RegularFamily

variable [NeZero N] {C : CubeSystem} {j cut : ℕ} {hj : j ≤ C.k}
    {P : PairSpaceParams N C G} {α₀ α₁ β K h β' : ℝ} {b : (C.pi j hj).Idx}
    {q : PairOn N ((C.pi j hj).cellBox b cut)} {u : Site C.size → G.carrier}
    {A : Form1 N C.size}

/-- Core `lem:cell-smooth`. Apply the same Taylor and Ward estimates with
the geometric radius of the singleton, using the touching cubes for support. -/
theorem CellTaylorAt.action (H : CellTaylorAt hj P α₀ α₁ K b cut q u A h β')
    (hα : Real.sqrt N * α₀ ≤ 1 / 2) (β : ℝ) {z : (C.cells j hj).Idx}
    (hz : z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites b)) :
    ‖(β : ℂ) * weightedAction ((C.cells j hj).hat z) q.toConfig -
      (cellAction N (C.pi j hj) (C.cells j hj) β).cellJet (C.spacing 0) P.setting.hG
        ((C.pi j hj).centre b) (gaugeCurvature (C.spacing 0) ((C.pi j hj).centre b) A)
        z (Cubes.enlarge {b})‖ ≤
      K * (|β| * 24) * (C.M : ℝ) ^ 4 * h ^ (4 + β') * 2 ^ 4 := by
  have hπ := Nat.le_of_dvd (C.pi j hj).side_pos (CubeSystem.cells_side_dvd_pi hj)
  have hb (l : ℕ) : (C.pi j hj).unionSites (Cubes.enlarge {b}) ⊆ (C.pi j hj).cellBox b l :=
    CubeGrid.unionSites_enlarge_singleton_subset_siteBox b
      (Nat.mul_le_mul_right _ (by omega : 2 ≤ l + 2))
  have h₁ := H (isRegular_cellAction hα β) _ (Cubes.mem_domains.mpr
    (CubeGrid.isConn_enlarge_singleton b)) z (CubeGrid.pointsIn_enlarge hz)
    0 ⟨le_rfl, Nat.cast_nonneg _⟩ (hb _) (hb _)
  rw [cellAction_eq hπ hz β _ (q.gauge (fun x ↦ u x)).toConfig (fun i ↦
    (PairOn.toConfig_of_mem (q.gauge (fun x ↦ u x)) (bondsIn_mono (hb cut) i.property)).symm),
    CubeGrid.weightedAction_cellBox_gauge hπ hz, cellAction_eq hπ hz β _ 1 (fun _ ↦ rfl)] at h₁
  simpa [weightedAction, plaquetteAction] using h₁

private theorem jet_sum {ι : Type} {s : Finset ι} {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) 0) :
    iteratedDeriv 2 (fun t ↦ ∑ i ∈ s, f i t) 0 = ∑ i ∈ s, iteratedDeriv 2 (f i) 0 := by
  simp only [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_fun_sum_apply hf,
    _root_.sum_apply]

private theorem jet_sum_sub {ι η : Type} {s : Finset ι} {I : ι → Finset η}
    {f : ι → η → ℝ → ℂ} {g : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, ∀ k ∈ I i, ContDiffAt ℝ 2 (f i k) 0)
    (hg : ∀ i ∈ s, ContDiffAt ℝ 2 (g i) 0) :
    (2 : ℂ)⁻¹ • iteratedDeriv 2 (fun t ↦ ∑ i ∈ s, ((∑ k ∈ I i, f i k t) - g i t)) 0 =
      ∑ i ∈ s, ((∑ k ∈ I i, (2 : ℂ)⁻¹ • iteratedDeriv 2 (f i k) 0) -
        (2 : ℂ)⁻¹ • iteratedDeriv 2 (g i) 0) := by
  have hs (i) (hi : i ∈ s) : ContDiffAt ℝ 2 (fun t ↦ ∑ k ∈ I i, f i k t) 0 :=
    ContDiffAt.sum (hf i hi)
  rw [jet_sum (f := fun i t ↦ (∑ k ∈ I i, f i k t) - g i t)
    (fun i hi ↦ (hs i hi).sub (hg i hi)), smul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [iteratedDeriv_fun_sub (hs i hi) (hg i hi), jet_sum (hf i hi), smul_sub, smul_sum]

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    {P₀ : DerivedConstants P.setting.hG C.L}
    {E : RegularFamily N (C.pi j hj) (C.cells j hj)} {E₀ κ : ℝ}

/-- In Core `lem:cell-smooth` the quadratic part retained from the action has
the same sign and factor of one half as in half of the affine energy. -/
theorem RegularFamily.IsRegular.half_cellEnergy_eq
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hL : 28 ≤ C.L) (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα : Real.sqrt N * α₀ ≤ 1 / 2)
    (β : ℝ) (Q : Finset (Site C.size)) (b : (C.pi j hj).Idx) (o : Site C.size)
    {F : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ} (hF : ∀ μ ν, F μ ν ∈ G.lieC) :
    (2 : ℂ)⁻¹ • E.cellEnergy (C.spacing 0) P.setting.hG β Q ((C.pi j hj).sites b) o F =
      ∑ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites b),
        ((∑ X ∈ (Cubes.domains (C.pi j hj).num).filter fun X ↦
          z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X) ∧ (C.pi j hj).unionSites X ⊆ Q,
          E.cellJet (C.spacing 0) P.setting.hG o F z X) -
          (cellAction N (C.pi j hj) (C.cells j hj) β).cellJet (C.spacing 0) P.setting.hG
            o F z (Cubes.enlarge {b})) := by
  let π := C.pi j hj
  let c := C.cells j hj
  let I := fun z ↦ (Cubes.domains π.num).filter fun X ↦
    z ∈ c.pointsIn (π.unionSites X) ∧ π.unionSites X ⊆ Q
  let U := fun t : ℝ ↦ expMul (C.spacing 0 : ℂ) ((t : ℂ) • constCurvatureForm (C.spacing 0) o F) 1
  let f := fun (D : RegularFamily N π c) z X (t : ℝ) ↦
    D X (PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG (π.unionSites X) (U t)) z
  let g := fun z ↦ f (cellAction N π c β) z (Cubes.enlarge {b})
  have he : (fun t ↦ E.cellSum (C.spacing 0) P.setting.hG β Q (π.sites b) (U t)) =
      fun t ↦ ∑ z ∈ c.pointsIn (π.sites b), ((∑ X ∈ I z, f E z X t) - g z t) := by
    funext t
    refine sum_congr rfl fun z hz ↦ ?_
    have hπ := Nat.le_of_dvd π.side_pos (CubeSystem.cells_side_dvd_pi hj)
    dsimp only [g, f]
    rw [cellAction_eq hπ hz β _ (U t) (fun _ ↦ rfl)]
    rfl
  have hA : ∀ μ x, constCurvatureForm (C.spacing 0) o F μ x ∈ G.lieC := by
    intro μ x
    rw [constCurvatureForm_apply]
    exact (G.lieCSubmodule P.setting.hG).smul_mem _ ((G.lieCSubmodule P.setting.hG).sum_mem
      fun i _ ↦ (G.lieCSubmodule P.setting.hG).smul_mem _ (hF i _))
  have hd {D : RegularFamily N π c} {e k : ℝ}
      (hD : D.IsRegular G (fun X ↦ pairSpace P j (π.unionSites X) α₀ α₁ α₀) e k)
      {X} (hX : X ∈ Cubes.domains π.num) {z} (hz : z ∈ c.pointsIn (π.unionSites X)) :
      ContDiffAt ℝ 2 (f D z X) 0 := by
    have ha := hD.analyticAt_term_expMul hP₀ hP hL hα₀ hα₁ hX hz hA
    have hd' := (ha.contDiffAt (n := 2)).restrict_scalars ℝ
    rw [← Complex.ofRealCLM.map_zero] at hd'
    exact hd'.comp 0 Complex.ofRealCLM.contDiff.contDiffAt
  rw [cellEnergy, he]
  exact jet_sum_sub (I := I) (f := f E) (g := g)
    (fun z _ X hx ↦ hd hE (mem_filter.mp hx).1 (mem_filter.mp hx).2.1)
    (fun z hz ↦ hd (isRegular_cellAction hα β)
      (Cubes.mem_domains.mpr (CubeGrid.isConn_enlarge_singleton b)) (CubeGrid.pointsIn_enlarge hz))

end CoreLean.WilsonLoop
