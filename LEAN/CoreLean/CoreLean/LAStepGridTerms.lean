module

public import CoreLean.DomainPair13
public import CoreLean.LAIIFC9
public import CoreLean.LAPairRepMap
public import CoreLean.LABgPot
public import CoreLean.LAStepGridGeo

@[expose] public section

/-! # The old terms of the two settings of a grid map of the step

BALABAN_CORE.tex, `prop:localised-action`(ii), the grid maps: the regular terms of the domains `X ⊂ Y` at the scales
`1 ≤ j ≤ n` correspond (`TermsCorr`), hence also those cut to these scales and to the points of `T^{(j)} ∩ X`, in the form
in which `VspaceDef_grid` reads them: the domain given by its fine sites, its image by its cubes (`domMap`), and the pair by
its transport (`pairPush`).
* `pairPush_corr` : the transport of a pair corresponds to the pair.
* `StepGrid.cut_terms` : the correspondence of the cut terms. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths WalkLocal BlockFormDirichlet PairConcrete RemainderLocal ParamExp WalkFamilies WalkBridge
  RetainedSmallField GridMaps GridMaps.WGrid

variable {N : ℕ} [NeZero N]

/-- **The transport of a pair corresponds to the pair**, bond by bond. -/
theorem _root_.CoreLean.GridMaps.WGrid.pairPush_corr {G : WGrid} {X : Set (Tor (ellT G.T.L G.T.mT))}
    {X' : Set (Tor (ellT G.T'.L G.T'.mT))} (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' X')
    (q : PairOn (N := N) G.T X) (μ : Fin 4) (x : Site (SequenceAverages.N0 G.T))
    (h : (μ, x) ∈ supportBondSet G.T (fineSet G.T X)) (h' : (G.τ.σ μ, G.τ.map x) ∈ supportBondSet G.T' (fineSet G.T' X')) :
    (pairPush hXX hXX' q).1 ⟨(G.τ.σ μ, G.τ.map x), h'⟩ = q.1 ⟨(μ, x), h⟩ ∧
      (pairPush hXX hXX' q).2 ⟨(G.τ.σ μ, G.τ.map x), h'⟩ = q.2 ⟨(μ, x), h⟩ := by
  have hx : x ∈ G.X := hXX h.1
  have e1 := pairConfig_push hXX hXX' q hx μ
  have e2 := formValue_push hXX hXX' q hx μ
  constructor
  · have a := scv_of_mem G.T' (pairPush hXX hXX' q).1 ⟨(G.τ.σ μ, G.τ.map x), h'⟩
    have b := scv_of_mem G.T q.1 ⟨(μ, x), h⟩
    exact a.symm.trans (e1.trans b)
  · have a := formValue_of_mem G.T' (pairPush hXX hXX' q).2 ⟨(G.τ.σ μ, G.τ.map x), h'⟩
    have b := formValue_of_mem G.T q.2 ⟨(μ, x), h⟩
    exact a.symm.trans (e2.trans b)

namespace StepGrid

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {rM : ℝ} {F : WalkNums}
  {mw : ℕ} {hmw : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {hj : n < 𝒢.S.k}
  {hmw' : mw ≤ (oldSeq 𝒢'.S n).mM} {hC' : RetainedBaseCells (oldSeq 𝒢'.S n) mw} {hj' : n < 𝒢'.S.k}
  {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {ΩD : Set (Tor (ellT (WalkFamilies.walkSeq 𝒢.S n mw hmw hC).L (WalkFamilies.walkSeq 𝒢.S n mw hmw hC).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw hC ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {ΩD' : Set (Tor (ellT (WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC').L (WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC').mT))} [Fact (𝒢'.S.IsWide ΩD')] {O' : StepObjs hG rM F hj' hmw' hC' ΩD' 𝒢'.Q 𝒢'.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {Y Z : Set 𝒢.Tr} {Z' : Set 𝒢'.Tr}

/-- **A union of cubes of `π_j`, `j ≤ n`, whose fine sites lie in `Y ∈ 𝐃_n` lies in `Y`.** -/
theorem sub_of_sites (hY : IsLocDomain 𝒢.S n Y) (hmn : 𝒢.S.mM + n ≤ 𝒢.S.mT + 𝒢.S.k)
    (hmw : mw ≤ (oldSeq 𝒢.S n).mM) (hC : RetainedBaseCells (oldSeq 𝒢.S n) mw) {j : ℕ} (hjn : j ≤ n) {X : Set 𝒢.Tr}
    (hX : IsCubeUnion 𝒢.S (gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) j) X) (hsub : ∀ x, 𝒢.S.ef x ∈ X → 𝒢.S.ef x ∈ Y) : X ⊆ Y := by
  intro y hy
  have h := cubeUnion_sub_centre_hat_le 𝒢.S n mw hmw hC hmn hjn hX hy
  obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 h
  obtain ⟨hcL, x, hxX, hxc⟩ := Finset.mem_filter.1 hc
  have hcL := (Set.Finite.mem_toFinset _).1 hcL
  obtain ⟨C, hCL, rfl⟩ := hY.isCubeUnion
  obtain ⟨c', hc', hxc'⟩ := mem_iUnion₂.1 (hsub x hxX)
  have e : c = c' := cell_unique (S := 𝒢.S) hmn hcL (hCL hc') hxc hxc'
  exact mem_iUnion₂.2 ⟨c', hc', e ▸ hyc⟩

/-- **The cut terms of the two settings correspond** (see the module documentation). -/
theorem cut_terms (D : StepGrid 𝒢 𝒢' O O' Z Z') (hY : 𝒢.YIn Y Z) (hmn : 𝒢.S.mM + n ≤ 𝒢.S.mT + 𝒢.S.k)
    {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀) (hE₀ : 0 ≤ E₀)
    (τ : GridMaps.GridMap 𝒢.S 𝒢'.S n (fineSet 𝒢.S Z)) (hτ : ∀ x ∈ fineSet 𝒢.S Z, D.τ.map x = τ.map x)
    (hσ : D.τ.σ = τ.σ)
    (hT : TermsCorr 𝒢 𝒢' 𝒞 𝒞' τ Y) (j : ℕ) (X : Set 𝒢.Tr) (z : 𝒢.Tr) (hτm : (OldTerm.triple j X z : OldTerm 𝒢.S).Mem 𝒢.OD)
    (hsub : ∀ x, 𝒢.S.ef x ∈ X → 𝒢.S.ef x ∈ Y)
    (hXX : fineSet D.W.T X ⊆ D.W.X) (hXX' : D.W.τ.map '' fineSet D.W.T X = fineSet D.W.T' (D.W.domMap j X))
    (p : PairOn (N := N) D.W.T X) (hp : p ∈ (𝒞.T j).dom.set X)
    (hr : τ.σ = 1 ∨ 𝒢.PairReal p) :
    (𝒞'.cutT hE₀ j).E (D.W.domMap j X) (pairPush (G := D.W) hXX hXX' p) (D.W.cellMap z) = (𝒞.cutT hE₀ j).E X p z := by
  obtain ⟨h1, h2, hz, hX, hzX, -⟩ := hτm
  have hXY : X ⊆ Y := sub_of_sites hY.1 hmn hmw hC h2 hX.isCubeUnion hsub
  have hYZ : Y ⊆ Z := Set.subset_union_left.trans hY.2
  have hzT : z ∈ 𝒢.S.TL j := (𝒢.OD.Zs_sub j hz).1
  have hz0 : 𝒢.S.ef (crd 𝒢.S 0 z) = z := latPt_spec 𝒢.S (m := 0) (n := j) (by
    rw [lat_piSide_eq, zero_add]; exact hzT)
  obtain ⟨x, hx⟩ : ∃ x, x = crd 𝒢.S 0 z := ⟨_, rfl⟩
  have hxX : x ∈ fineSet 𝒢.S X := by rw [hx]; show 𝒢.S.ef _ ∈ X; rw [hz0]; exact hzX
  have hxm : D.τ.map x = τ.map x := hτ x (hYZ (hXY hxX))
  have hjm : 0 + j ≤ 𝒢.S.mM + n + 1 := by omega
  have hz'T : D.W.cellMap z ∈ 𝒢'.S.TL j := D.W.cellMap_TL (j := j)
    (fun h μ => (Int.natCast_dvd_natCast.2 (pow_dvd_pow 𝒢.S.L hjm)).trans (D.τ.v_dvd h μ))
    (pow_dvd_N0 𝒢.S hj hjm) (L_same 𝒢 𝒢' ▸ pow_dvd_N0 𝒢'.S hj' (by rw [mM_same 𝒢 𝒢']; exact hjm)) hzT (hx ▸ hXX hxX)
  have ez : D.W.cellMap z = 𝒢'.S.ef (D.τ.map x) := by rw [hx]; rfl
  have hz'X : D.W.cellMap z ∈ D.W.domMap j X := by
    rw [ez]
    have h : D.W.τ.map x ∈ fineSet D.W.T' (D.W.domMap j X) := hXX' ▸ Set.mem_image_of_mem _ hxX
    exact h
  have hon : MapsOnto 𝒢 𝒢' τ X (D.W.domMap j X) :=
    (Set.image_congr fun y hy => (hτ y (hYZ (hXY hy))).symm).trans hXX'
  have hq : PairCorr 𝒢 𝒢' τ p (pairPush (G := D.W) hXX hXX' p) := by
    intro μ y h h'
    have hy : D.τ.map y = τ.map y := hτ y (hYZ (hXY h.1))
    have key : ∀ y' (_ : y' = D.τ.map y) (μ' : Fin 4) (_ : μ' = D.τ.σ μ) (h' : (μ', y') ∈ supportBondSet 𝒢'.S (fineSet 𝒢'.S (D.W.domMap j X))),
        (pairPush (G := D.W) hXX hXX' p).1 ⟨(μ', y'), h'⟩ = p.1 ⟨(μ, y), h⟩ ∧
          (pairPush (G := D.W) hXX hXX' p).2 ⟨(μ', y'), h'⟩ = p.2 ⟨(μ, y), h⟩ := by
      rintro _ rfl _ rfl h'
      exact pairPush_corr hXX hXX' p μ y h h'
    exact key _ hy.symm _ (congrArg (fun s : Equiv.Perm (Fin 4) => s μ) hσ.symm) h'
  have hxz : 𝒢.S.ef x = z := by rw [hx]; exact hz0
  -- the image of the domain is a domain
  have hdom : IsLocDomain 𝒢'.S j (D.W.domMap j X) := by
    have hmj : 𝒢.S.mM + j ≤ 𝒢.S.mM + n + 1 := by omega
    have hpw : 𝒢.S.L ^ (𝒢.S.mM + j) ≤ 𝒢.S.L ^ (𝒢.S.mM + n + 1) := Nat.pow_le_pow_right 𝒢.S.Lpos hmj
    refine WGrid.isLocDomain_domMap (G := D.W) (mM_same 𝒢 𝒢')
      (fun h μ => (Int.natCast_dvd_natCast.2 (pow_dvd_pow 𝒢.S.L hmj)).trans (D.τ.v_dvd h μ))
      (pow_dvd_N0 𝒢.S hj hmj) (L_same 𝒢 𝒢' ▸ pow_dvd_N0 𝒢'.S hj' (by rw [mM_same 𝒢 𝒢']; exact hmj))
      (by
        have h := N0_large 𝒢.wide hj
        have h' : 2 * 𝒢.S.L ^ (𝒢.S.mM + j) < SequenceAverages.N0 𝒢.S := by omega
        exact_mod_cast h')
      (by
        have h := N0_large 𝒢'.wide hj'
        rw [L_same 𝒢 𝒢', mM_same 𝒢 𝒢'] at h
        have h' : 2 * 𝒢.S.L ^ (𝒢.S.mM + j) < SequenceAverages.N0 𝒢'.S := by omega
        exact_mod_cast h')
      (by show 𝒢.S.mM + j ≤ 𝒢.S.mT + 𝒢.S.k; omega) hX fun c hc => hXX ?_
    obtain ⟨hcL, hcX⟩ := hc
    show 𝒢.S.ef (crd 𝒢.S 0 c) ∈ X
    rw [latPt_spec 𝒢.S (m := 𝒢.S.mM) (n := j) hcL]
    exact hcX (Metric.mem_closedBall_self (div_nonneg (piSide_pos (S := 𝒢.S) 𝒢.S.mM j).le zero_le_two))
  have hmain := hT j h1 h2 X hXY hX _ hdom hon x hxX (by rw [hxz]; exact hzT) p hp _ hq hr
  rw [hxz, ← hxm, ← ez] at hmain
  have e1 : (𝒞'.cutT hE₀ j).E (D.W.domMap j X) (pairPush (G := D.W) hXX hXX' p) (D.W.cellMap z) =
      (𝒞'.T j).E (D.W.domMap j X) (pairPush (G := D.W) hXX hXX' p) (D.W.cellMap z) :=
    ite_eq_left ⟨⟨h1, h2⟩, hz'T, hz'X⟩
  have e2 : (𝒞.cutT hE₀ j).E X p z = (𝒞.T j).E X p z := ite_eq_left ⟨⟨h1, h2⟩, hzT, hzX⟩
  exact e1.trans (hmain.trans e2.symm)

end StepGrid
end RetainedUnit
end CoreLean
