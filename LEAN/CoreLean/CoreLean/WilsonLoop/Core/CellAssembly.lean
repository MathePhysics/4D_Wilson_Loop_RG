module

public import CoreLean.WilsonLoop.Core.CellAction
public import CoreLean.WilsonLoop.Core.CellOmitted

/-!
# Assembly of the quadratic comparison

Core `lem:cell-smooth`. Index both sums by all domains through the cell.
The residual is the difference of the two readings on near domains, the
negative affine term on omitted domains in the energy box, and zero outside
the box. Charge the action difference to the singleton.

## Main statements

`CellTaylorAt.exists_cellResidual` expresses the error as a sum over domains.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField

variable {n : ℕ} [NeZero n] {π c : CubeGrid n} {b : π.Idx} {cut : ℕ}
    {Q : Finset (Site n)}

private theorem sum_extend {ι : Type} [DecidableEq ι] {s t : Finset ι} (hs : s ⊆ t)
    (f : s → ℂ) :
    (∑ i ∈ t, if h : i ∈ s then f ⟨i, h⟩ else 0) = ∑ i ∈ s.attach, f i := by
  let g := fun i ↦ if h : i ∈ s then f ⟨i, h⟩ else 0
  refine (sum_subset (f := g) hs (fun i _ hi ↦ dite_eq_right hi)).symm.trans ?_
  rw [← sum_attach s g]
  exact sum_congr rfl fun i _ ↦ dite_eq_left i.property

private theorem pointsIn_iff {X : Finset π.Idx} {z : c.Idx} (hz : z ∈ c.pointsIn (π.sites b)) :
    z ∈ c.pointsIn (π.unionSites X) ↔ b ∈ X := by
  rw [CubeGrid.mem_pointsIn, CubeGrid.mem_unionSites,
    CubeGrid.mem_sites.mp (CubeGrid.mem_pointsIn.mp hz)]

private theorem exists_residual (hQ : π.cellBox b cut ⊆ Q)
    (f : c.Idx → π.cellDomains b cut → ℂ) (g : c.Idx → Finset π.Idx → ℂ)
    (a a' : c.Idx → ℂ) (w : Finset π.Idx → ℝ) (hw : ∀ X, 0 ≤ w X)
    {K J D : ℝ} (hK : 0 ≤ K) (hJ : 0 ≤ J) (hD : 0 ≤ D)
    (hf : ∀ z ∈ c.pointsIn (π.sites b), ∀ X : π.cellDomains b cut,
      ‖f z X - g z X.val‖ ≤ K * w X.val)
    (hg : ∀ z ∈ c.pointsIn (π.sites b), ∀ X ∈ Cubes.domains π.num, b ∈ X →
      (cut : ℝ) < π.linSize X → π.unionSites X ⊆ Q → ‖g z X‖ ≤ J * w X)
    (ha : ∀ z ∈ c.pointsIn (π.sites b), ‖a z - a' z‖ ≤ D * w {b}) :
    ∃ R : c.Idx → Finset π.Idx → ℂ,
      (∀ z X, ¬π.unionSites X ⊆ Q → R z X = 0) ∧
      (∀ z ∈ c.pointsIn (π.sites b), ∀ X ∈ Cubes.domains π.num, b ∈ X →
        ‖R z X‖ ≤ (K + J + D) * w X) ∧
      (∑ z ∈ c.pointsIn (π.sites b), ((∑ X ∈ (π.cellDomains b cut).attach, f z X) - a z)) -
      (∑ z ∈ c.pointsIn (π.sites b), ((∑ X ∈ (Cubes.domains π.num).filter fun X ↦
        z ∈ c.pointsIn (π.unionSites X) ∧ π.unionSites X ⊆ Q, g z X) - a' z)) =
      ∑ z ∈ c.pointsIn (π.sites b), ∑ X ∈ Cubes.domains π.num with b ∈ X, R z X := by
  let I := (Cubes.domains π.num).filter fun X ↦ b ∈ X
  have hs : π.cellDomains b cut ⊆ I := fun X hx ↦
    mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩
  have hb : ({b} : Finset π.Idx) ∈ π.cellDomains b cut :=
    mem_filter.mpr ⟨Cubes.mem_domains.mpr (Cubes.isConn_singleton b), mem_singleton_self _,
      by rw [CubeGrid.linSize_singleton]; positivity⟩
  have hin {X} (hx : X ∈ π.cellDomains b cut) : π.unionSites X ⊆ Q :=
    (CubeGrid.unionSites_subset_cellBox hx).trans hQ
  let F := fun z X ↦ if h : X ∈ π.cellDomains b cut then f z ⟨X, h⟩ else 0
  let G := fun z X ↦ if π.unionSites X ⊆ Q then g z X else 0
  refine ⟨fun z X ↦ F z X - G z X - if X = {b} then a z - a' z else 0, ?_, ?_, ?_⟩
  · intro z X ho
    have hne : X ≠ {b} := fun he ↦ ho (he.symm ▸ hin hb)
    simp [F, G, ho, hne, mt hin ho]
  · intro z hz X hx hbx
    rw [add_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · by_cases h : X ∈ π.cellDomains b cut
      · simp only [F, G, dite_eq_left h, ite_eq_left (hin h)]
        exact (hf z hz ⟨X, h⟩).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hJ) (hw _))
      have hd : (cut : ℝ) < π.linSize X :=
        lt_of_not_ge fun h' ↦ h (mem_filter.mpr ⟨hx, hbx, h'⟩)
      simp only [F, G, dite_eq_right h, zero_sub, norm_neg]
      split
      · exact (hg z hz X hx hbx hd ‹_›).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK) (hw _))
      · rw [norm_zero]
        exact mul_nonneg (by positivity) (hw _)
    · split
      · subst X
        exact ha z hz
      · rw [norm_zero]
        exact mul_nonneg hD (hw _)
  · rw [← sum_sub_distrib]
    refine sum_congr rfl fun z hz ↦ ?_
    have hg' : (∑ X ∈ I, G z X) = ∑ X ∈ (Cubes.domains π.num).filter fun X ↦
        z ∈ c.pointsIn (π.unionSites X) ∧ π.unionSites X ⊆ Q, g z X := by
      simp only [G, I, ← sum_filter, filter_filter, pointsIn_iff hz]
    change _ = ∑ X ∈ I, _
    rw [sum_sub_distrib, sum_sub_distrib, show (∑ X ∈ I, F z X) = _ from sum_extend hs (f z),
      hg', sum_ite_eq', ite_eq_left (hs hb)]
    abel

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {C : CubeSystem} {P : PairSpaceParams N C G}
    {P₀ : DerivedConstants P.setting.hG C.L} {j m : ℕ} {hj : j ≤ C.k}
    {E : RegularFamily N (C.pi j hj) (C.cells j hj)} {α₀ α₁ E₀ κ δ t β β' K D : ℝ}
    {b : (C.pi j hj).Idx} {q : PairOn N ((C.pi j hj).cellBox b (C.L ^ (m - 1) / 8))}
    {u : Site C.size → G.carrier} {A : Form1 N C.size}

/-- Core `lem:cell-smooth`. The difference with half the complex affine
energy, with a pointwise estimate on the residual before either sum. -/
theorem CellTaylorAt.exists_cellResidual
    (H : CellTaylorAt hj P α₀ α₁ K b (C.L ^ (m - 1) / 8) q u A ((C.L : ℝ) ^ m)⁻¹ β')
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hsimple : G.IsSimple) (hL : 28 ≤ C.L) (hP₀ : P₀.Good)
    (hP : P.setting.consts.SameNumbers P₀) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hα : Real.sqrt N * α₀ ≤ 1 / 2) (hδ : 0 < δ) (hm : IsCellRadius P j α₀ α₁ δ)
    (hE₀ : 0 ≤ E₀) (hK : 0 ≤ K) (hD : 0 ≤ D) (hc : |β| ≤ D * E₀)
    (hn : 12 ≤ C.size) (hm' : 1 ≤ m) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hβ : β' ≤ 1)
    (hQ : (C.pi j hj).cellBox b (C.L ^ (m - 1) / 8) ⊆ siteBox ((C.pi j hj).centre b) (C.size / 4))
    (hF : ∀ μ ν, gaugeCurvature (C.spacing 0) ((C.pi j hj).centre b) A μ ν ∈ G.lieC)
    (hf : ∀ μ ν, C.spacing j ^ 2 *
      ‖gaugeCurvature (C.spacing 0) ((C.pi j hj).centre b) A μ ν‖ ≤
        32832 * ((C.L : ℝ) ^ m)⁻¹ ^ 2 * t) :
    ∃ R : (C.cells j hj).Idx → Finset (C.pi j hj).Idx → ℂ,
      (∀ z X, ¬(C.pi j hj).unionSites X ⊆ siteBox ((C.pi j hj).centre b) (C.size / 4) →
        R z X = 0) ∧
      (∀ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites b),
        ∀ X ∈ Cubes.domains (C.pi j hj).num, b ∈ X →
          ‖R z X‖ ≤ (K + cellOmittedConst C.L δ + K * D * 24) * E₀ * (C.M : ℝ) ^ 4 *
            ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β') * Real.exp (-κ * (C.pi j hj).linSize X) *
            ((C.pi j hj).linSize X + 2) ^ 4) ∧
      E.nearCellSum β b (C.L ^ (m - 1) / 8) q u -
        (2 : ℂ)⁻¹ • E.cellEnergy (C.spacing 0) P.setting.hG β
          (siteBox ((C.pi j hj).centre b) (C.size / 4)) ((C.pi j hj).sites b)
          ((C.pi j hj).centre b) (gaugeCurvature (C.spacing 0) ((C.pi j hj).centre b) A) =
        ∑ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites b),
          ∑ X ∈ Cubes.domains (C.pi j hj).num with b ∈ X, R z X := by
  let π := C.pi j hj
  let c := C.cells j hj
  let o := π.centre b
  let cut := C.L ^ (m - 1) / 8
  let h := ((C.L : ℝ) ^ m)⁻¹
  let F := gaugeCurvature (C.spacing 0) o A
  let w := fun X ↦ E₀ * (C.M : ℝ) ^ 4 * h ^ (4 + β') * Real.exp (-κ * π.linSize X) *
    (π.linSize X + 2) ^ 4
  have hw (X) : 0 ≤ w X := by unfold w h; positivity
  have hJ : 0 ≤ cellOmittedConst C.L δ := cellOmittedConst_nonneg _ _
  have hD' : 0 ≤ K * D * 24 := by positivity
  let f := fun z (X : π.cellDomains b cut) ↦
    E X.val ((q.gauge fun x ↦ u x).interiorPart.restrict
      (CubeGrid.unionSites_subset_cellBox X.property)) z - E X.val .trivial z
  let g := E.cellJet (C.spacing 0) P.setting.hG o F
  let a := fun z ↦ (β : ℂ) * weightedAction (c.hat z) q.toConfig
  let a' := fun z ↦ (RegularFamily.cellAction N π c β).cellJet (C.spacing 0)
    P.setting.hG o F z (Cubes.enlarge {b})
  have hnear (z) (hz : z ∈ c.pointsIn (π.sites b)) (X : π.cellDomains b cut) :
      ‖f z X - g z X.val‖ ≤ K * w X.val := by
    obtain ⟨hx, hb, hd⟩ := mem_filter.mp X.property
    exact (H hE X.val hx z ((pointsIn_iff hz).mpr hb) (π.linSize X.val)
      ⟨CubeGrid.linSize_nonneg _, hd⟩ (CubeGrid.unionSites_subset_siteBox_centre
        (Cubes.mem_domains.mp hx) (Nat.le_ceil _) hb)
      (CubeGrid.unionSites_subset_cellBox X.property)).trans_eq (by unfold w; ring)
  have hfar (z) (hz : z ∈ c.pointsIn (π.sites b)) (X) (hx : X ∈ Cubes.domains π.num)
      (hb : b ∈ X) (hd : (cut : ℝ) < π.linSize X) (hq : π.unionSites X ⊆ siteBox o (C.size / 4)) :
      ‖g z X‖ ≤ cellOmittedConst C.L δ * w X :=
    (hE.norm_cellJet_omitted_le hsimple hL hP₀ hP hα₀ hα₁ hδ hm hE₀ hn hm' ht hβ hx hb hd hq
      ((pointsIn_iff hz).mpr hb) hF hf).trans_eq (by unfold w h π; ring)
  have hact (z) (hz : z ∈ c.pointsIn (π.sites b)) :
      ‖a z - a' z‖ ≤ K * D * 24 * w {b} := by
    refine (H.action hα β hz).trans ?_
    unfold w h
    rw [CubeGrid.linSize_singleton, mul_zero, Real.exp_zero, zero_add]
    calc
      _ ≤ K * (D * E₀ * 24) * (C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β') * 2 ^ 4 := by
        gcongr
      _ = _ := by ring
  obtain ⟨R, hout, hR, he⟩ := exists_residual hQ f g a a' w hw hK hJ hD' hnear hfar hact
  refine ⟨R, hout, fun z hz X hx hb ↦ (hR z hz X hx hb).trans_eq ?_, ?_⟩
  · unfold w h π
    ring
  · rw [hE.half_cellEnergy_eq hL hP₀ hP hα₀ hα₁ hα β _ b o hF]
    exact he

end CoreLean.WilsonLoop
