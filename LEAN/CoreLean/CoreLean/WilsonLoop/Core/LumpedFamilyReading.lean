module

public import CoreLean.WilsonLoop.Core.LumpedOscillationDisc
public import CoreLean.WilsonLoop.Core.PlaquetteActionOn
public import CoreLean.WilsonLoop.Proof.CellTermBound

/-!
# Regular and cell readings on a disc

Core (`BALABAN_CORE.tex`), `def:lower-cells`, `lem:cell-smooth` and
`lem:lumped-oscillation`(5). The second family is read over one gauge
field. The first family is holomorphic on the pair space. The smooth
cell bound keeps the cancellation with the coupling term.
-/

@[expose] public section

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Metric CubeGrid RetainedSmallField Lattices GaugeGroup

namespace LumpedOscillation

variable {N m : ℕ} [NeZero m] {G : GaugeGroup N} {π g : CubeGrid m}
  {E : RegularFamily N π g} {E₀ κ Z : ℝ} {Y : Finset π.Idx} {y : g.Idx}
  {q : ℂ → PairOn N (π.unionSites Y)}

/-- The first regular family on a disc of pairs. -/
theorem norm_regular_disc {A : PairSets N π} (h : E.IsRegular G A E₀ κ)
    (hY : Y ∈ Cubes.domains π.num) (hy : y ∈ g.pointsIn (π.unionSites Y))
    (hZ : 1 < Z) (ha : AnalyticOnNhd ℂ (PairOn.toAmbient ∘ q) (ball 0 Z))
    (hm : Set.MapsTo q (ball 0 Z) (A Y ∩ {p | p.MemComplexified G})) :
    ‖E Y (q 1) y - E Y (q 0) y‖ ≤ 2 * (E₀ * Real.exp (-κ * π.linSize Y)) / Z := by
  have hh := (h.holomorphicNear Y hY y hy).holomorphicOn.analyticOnNhd_comp
    isOpen_ball ha.differentiableOn hm
  refine norm_change_on_disc hZ hh ?_
  intro z hz
  rw [two_mul]
  exact (norm_sub_le ..).trans (add_le_add (h.norm_le Y hY y hy _ (hm hz).1)
    (h.norm_le Y hY y hy _ (hm (mem_ball_self (one_pos.trans hZ))).1))

/-- The second family on a disc over a fixed gauge field, using precisely
the class in `RegularFamily.IsRegularAlong`. -/
theorem norm_derived_disc {A : PairSetsOver N π} (h : E.IsRegularAlong G A E₀ κ)
    (hY : Y ∈ Cubes.domains π.num) (hy : y ∈ g.pointsIn (π.unionSites Y))
    (hZ : 1 < Z) (ha : AnalyticOnNhd ℂ (PairOn.toAmbient ∘ q) (ball 0 Z))
    (U : Config N m) (hm : ∀ z ∈ ball (0 : ℂ) Z, (q z,U) ∈ A Y ∧ (q z).MemComplexified G) :
    ‖E Y (q 1) y - E Y (q 0) y‖ ≤ 2 * (E₀ * Real.exp (-κ * π.linSize Y)) / Z := by
  have hh : AnalyticOnNhd ℂ (fun z ↦ E Y (q z) y) (ball 0 Z) := by
    intro z hz
    have he := isOpen_ball.eventually_mem hz
    exact HolomorphicAlongFamilies.analyticAt_comp (h.holomorphicAlong Y hY y hy U)
      (ψ := q) (he.mono fun w hw ↦ (ha w hw).differentiableAt) (he.mono hm)
  refine norm_change_on_disc hZ hh ?_
  intro z hz
  rw [two_mul]
  exact (norm_sub_le ..).trans (add_le_add (h.norm_le Y hY y hy _ ⟨U,(hm z hz).1⟩)
    (h.norm_le Y hY y hy _ ⟨U,(hm 0 (mem_ball_self (one_pos.trans hZ))).1⟩))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {S : Set V}

/-- The action with a fixed cutoff or a base point weight is analytic
along a family of configurations. -/
theorem analyticOnNhd_bodyAction (w : Site m → ℝ) {U : V → Config N m}
    (ha : ∀ μ x, AnalyticOnNhd ℂ (fun z ↦ (U z μ x : Matrix (Fin N) (Fin N) ℂ)) S) :
    AnalyticOnNhd ℂ (fun z ↦ weightedAction w (U z)) S := by
  intro z hz
  unfold weightedAction plaquetteAction
  refine Finset.analyticAt_fun_sum _ fun x _ ↦ Finset.analyticAt_fun_sum _ fun μ _ ↦
    Finset.analyticAt_fun_sum _ fun ν _ ↦ ?_
  by_cases h : μ < ν
  · simp only [ite_eq_left h]
    exact analyticAt_const.mul (actionTerm_family_analyticAt U (fun i y ↦ ha i y z hz)
      (fun i y ↦ (ha i y z hz).val_units_inv) μ ν x)
  · simp only [ite_eq_right h]
    exact analyticAt_const

variable {C : CubeSystem} {n j : ℕ} {ℓ : Label C n} {hj : j ≤ C.k}
  {P : Type*} {T : TermAction N C P} {D : DensityCouplings N C}

/-- The cell term of the body is analytic where all its near domains
are in the regular pair space. -/
theorem analyticOnNhd_bodyCell [FiniteDimensional ℂ V] (hS : IsOpen S)
    (a : ℂ) (hG : G.LieInput) (T : TermAction N C P) {A : PairSets N (C.pi j hj)}
    (hE : (D.E j hj).IsRegular G A E₀ κ) {b : (C.pi j hj).Idx} {U : V → Config N C.size}
    (ha : ∀ μ x, AnalyticOnNhd ℂ (fun z ↦ (U z μ x : Matrix (Fin N) (Fin N) ℂ)) S)
    (hc : ∀ z ∈ S, ∀ μ x, U z μ x ∈ G.complexified)
    (hm : ∀ y ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites b),
      (C.cells j hj).centre y ∈ ℓ.innerΛ j hj → ∀ Y ∈ ℓ.nearDomains hj b y,
      ∀ z ∈ S, PairOn.ofCurrent a hG _ (U z) ∈ A Y) :
    AnalyticOnNhd ℂ (fun z ↦ T.cellTerm D ℓ a hG hj b (U z)) S := by
  unfold TermAction.cellTerm
  refine Finset.analyticOnNhd_fun_sum _ fun y hy ↦ AnalyticOnNhd.sub ?_
    (analyticOnNhd_const.mul (analyticOnNhd_bodyAction _ ha))
  by_cases h : (C.cells j hj).centre y ∈ ℓ.innerΛ j hj
  · simp only [ite_eq_left h]
    refine Finset.analyticOnNhd_fun_sum _ fun Y hY ↦ AnalyticOnNhd.sub ?_ analyticOnNhd_const
    obtain ⟨hd,hp,_⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hY).1
    refine (hE.holomorphicNear Y hd y hp).holomorphicOn.analyticOnNhd_comp
      (ψ := fun z ↦ PairOn.ofCurrent a hG _ (U z)) hS ?_ ?_
    · exact fun z hz ↦ (PairOn.analyticAt_toAmbient_ofCurrent a hG _ (U := U)
        (fun μ x ↦ ha μ x z hz)).differentiableAt.differentiableWithinAt
    · exact fun z hz ↦ ⟨hm y hy h Y hY z hz, PairOn.memComplexified_ofCurrent a hG (hc z hz)⟩
  · simp only [ite_eq_right h]
    exact analyticOnNhd_const

/-- The bound of the actual cell term at a complex smooth configuration
of a layer at least two orders above the scale of the cell. Both readings
and the estimate come from `lem:cell-smooth`. -/
theorem exists_norm_smooth_cellTerm [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L) :
    ∃ Mc : ℕ, ∀ {P₀ : DerivedConstants G.lieInput_of_compactSpace L}, P₀.Good →
    ∀ {βd : ℝ}, βd ≤ P₀.βb → ∀ (Br : ℝ) (mc eM : ℕ), Mc ≤ L ^ mc →
    ∀ {α₀ α₁ κ : ℝ}, 0 < α₀ → 0 < α₁ → polarisationKappa ≤ κ → ∀ K₉ : ℝ,
    ∃ cD : ℝ, 0 < cD ∧ ∀ β' ∈ Set.Ioc 0 βd, ∃ CD : ℝ,
      ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.HasNumbers P₀ βd Br mc →
      ∀ {n j : ℕ} {ℓ : Label C n} (hj : j + 1 ≤ C.k) {P : Type*} (T : TermAction N C P)
        (D : DensityCouplings N C) {E₀ : ℝ},
        ℓ.Separated → ℓ.IsCutoff (j + 1) hj (T.cutoff (j + 1)) →
        (D.E (j + 1) hj).IsRegular G
          (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀) E₀ κ →
        c.IsCovariantFamily hj (D.E (j + 1) hj) →
      ∀ {ℓr : ℝ}, 32 * (C.M : ℝ) * C.L ^ C.k ≤ ℓr → ℓr ≤ C.size →
        c.IsRefCoeff K₉ ℓr hj (D.E (j + 1) hj) E₀ (D.β (j + 1)) →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, (C.M : ℝ) * t ≤ cD →
      ∀ (b : (C.pi (j + 1) hj).Idx), j + 1 + 2 ≤ ℓ.cellLayer hj b →
      ∀ U : Config N C.size, (∀ μ x, U μ x ∈ G.complexified) →
        let m := ℓ.cellLayer hj b - (j + 1)
        IsSmoothPair (S := C.toScales) G (j + 1) βd ((C.L : ℝ) ^ m)⁻¹ t β'
          (PairOn.ofCurrent (C.spacing 0) c.hG (ℓ.lowerCellCube hj b) U) →
        ‖T.cellTerm D ℓ (C.spacing 0) c.hG hj b U‖ ≤
          CD * E₀ * (C.M : ℝ) ^ 8 * ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β') := by
  obtain ⟨Mc,H⟩ := exists_norm_nearCellSum_le hsimple hL
  refine ⟨Mc,?_⟩
  intro P₀ hP₀ βd hβd Br mc eM hMc α₀ α₁ κ hα₀ hα₁ hκ K₉
  obtain ⟨cD,hcD,H'⟩ := H hP₀ hβd Br mc eM hMc hα₀ hα₁ hκ K₉
  refine ⟨cD,hcD,?_⟩
  intro β' hβ'
  obtain ⟨CD,HC⟩ := H' β' hβ'
  refine ⟨CD,?_⟩
  intro C hCL hCe c hK Pp hp n j ℓ hj P T D E₀ hs hφ hE hcov ℓr hℓr hℓs href
    t ht htc b hb U hUc m hq
  have hjm : j + 1 + m ≤ C.k := by
    unfold m
    have := (ℓ.topLayer_le {(C.pi (j + 1) hj).centre b}).trans ℓ.ord_le
    change ℓ.cellLayer hj b ≤ C.k at this
    omega
  have hL₁ : (1 : ℝ) ≤ C.L := Nat.one_le_cast.2 C.L_pos
  have hsum := HC C hCL hCe c hK Pp hp hj _ hE hcov hℓr hℓs href m (by unfold m; omega)
    (le_trans (by gcongr) hℓr) t ht htc b
  have hreach : C.L ^ (m - 1) / 8 = ℓ.cellReach hj b := by
    rw [Label.cellReach,ite_eq_left hb]
  rw [hreach] at hsum
  obtain ⟨u,A,F,hrep⟩ := hq
  obtain ⟨hread,hbound⟩ := hsum _ u A F hrep
  have hlocal : (D.E (j + 1) hj).HasLocalCellBound (C.spacing 0) c.hG (D.β (j + 1)) ℓ b U
      (CD * E₀ * (C.M : ℝ) ^ 8 * ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β')) :=
    ⟨fun h ↦ (h.not_ge hb).elim, fun _ ↦ ⟨u,fun Y hY hy y hyy ↦
      (hread Y hY hy).2 (PairOn.memComplexified_ofCurrent _ c.hG hUc) y hyy,hbound⟩⟩
  rw [T.cellTerm_eq_localCellSum D hs (Nat.succ_pos _) hφ c.hG hb]
  exact hlocal.norm_localCellSum_le

/-- A bound without cancellation for the first two layers of the cell,
using the complex plaquette estimate of `prop:lower-scale-chain`. -/
theorem norm_shallow_cellTerm [NeZero N] {A : PairSets N (C.pi j hj)}
    (hE : (D.E j hj).IsRegular G A E₀ κ) (hκ : kappaC ≤ κ) (h₀ : 0 ≤ E₀)
    (hφ : ℓ.IsCutoff j hj (T.cutoff j)) (a : ℝ) (hG : G.LieInput)
    {b : (C.pi j hj).Idx} {U : Config N C.size}
    (hm : ∀ y ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites b),
      (C.cells j hj).centre y ∈ ℓ.innerΛ j hj → ∀ Y ∈ ℓ.nearDomains hj b y,
      PairOn.ofCurrent a hG _ U ∈ A Y ∧ PairOn.trivial ∈ A Y)
    (hp : ∀ y ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites b),
      ∀ x, T.cutoff j x ≠ 0 → (C.cells j hj).hat y x ≠ 0 → ∀ μ ν : Fin 4, μ < ν →
      ‖((plaq U μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        (1 / 2) / ((C.cells j hj).side : ℝ) ^ 2) :
    ‖T.cellTerm D ℓ a hG hj b U‖ ≤
      (C.M : ℝ) ^ 4 * (2 * (E₀ * PolymerGrid.D7) + |D.β j| * 24) := by
  have hcard : #((C.cells j hj).pointsIn ((C.pi j hj).sites b)) = C.M ^ 4 := by
    rw [← unionSites_singleton,card_pointsIn_unionSites (C.cells_side_dvd_pi hj),
      card_singleton,one_mul,CubeSystem.pi_side,Scales.cells_side,Nat.mul_div_cancel _ (pow_pos C.L_pos _)]
  unfold TermAction.cellTerm
  rw [← Nat.cast_pow, ← hcard, ← nsmul_eq_mul]
  refine (norm_sum_le ..).trans (sum_le_card_nsmul _ _ _ fun y hy ↦ ?_)
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · split_ifs with hi
    · have hd : ∀ Y ∈ ℓ.nearDomains hj b y, (0 : ℝ) ≤ (C.pi j hj).linSize Y :=
        fun _ _ ↦ linSize_nonneg _
      have hsub : ℓ.nearDomains hj b y ⊆ ℓ.baseDomains hj y := filter_subset _ _
      have h₁ := hE.norm_sum_baseDomains_le (a := a) (hG := hG) hκ h₀ (V := U)
        (fun Y hY ↦ (hm y hy hi Y hY).1) hsub hd
      have h₂ := hE.norm_sum_baseDomains_le (a := a) (hG := hG) hκ h₀ (V := 1)
        (fun Y hY ↦ by rw [PairOn.ofCurrent_one]; exact (hm y hy hi Y hY).2) hsub hd
      rw [sum_sub_distrib,two_mul]
      simp only [mul_zero,neg_zero,Real.exp_zero,mul_one] at h₁ h₂
      exact (norm_sub_le ..).trans (add_le_add h₁ h₂)
    · have := PolymerGrid.D7_pos
      rw [norm_zero]
      positivity
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (norm_weightedAction_mul_hat_le hφ.nonneg hφ.le_one (by norm_num)
      le_rfl (hp y hy)).trans (by norm_num)

/-- The two cases of the cell estimate on the disc of part (5).
The constant in the second branch also covers the adjacent layer. Its
power of `L` is independent of the depth. -/
theorem exists_body_cell_disc [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L) :
    ∃ Mc : ℕ, ∀ {P₀ : DerivedConstants G.lieInput_of_compactSpace L}, P₀.Good →
    ∀ {βd : ℝ}, βd ≤ P₀.βb → ∀ (Br : ℝ) (mc eM : ℕ), Mc ≤ L ^ mc →
    ∀ {α₀ α₁ κ : ℝ}, 0 < α₀ → 0 < α₁ → polarisationKappa ≤ κ → ∀ K₉ : ℝ,
    ∃ cD : ℝ, 0 < cD ∧ ∀ β' ∈ Set.Ioc 0 βd, ∃ CD : ℝ,
      ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.HasNumbers P₀ βd Br mc →
      ∀ {n j : ℕ} {ℓ : Label C n} (hj : j + 1 ≤ C.k) {P : Type*} (T : TermAction N C P)
        (D : DensityCouplings N C) {E₀ : ℝ}, 0 ≤ E₀ → kappaC ≤ κ →
        ℓ.Separated → ℓ.IsCutoff (j + 1) hj (T.cutoff (j + 1)) →
        (D.E (j + 1) hj).IsRegular G
          (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀) E₀ κ →
        c.IsCovariantFamily hj (D.E (j + 1) hj) →
      ∀ {ℓr : ℝ}, 32 * (C.M : ℝ) * C.L ^ C.k ≤ ℓr → ℓr ≤ C.size →
        c.IsRefCoeff K₉ ℓr hj (D.E (j + 1) hj) E₀ (D.β (j + 1)) →
      ∀ (b : (C.pi (j + 1) hj).Idx) (Z : ℝ), 1 < Z →
      ∀ U : ℂ → Config N C.size,
      (∀ μ x, AnalyticOnNhd ℂ (fun z ↦ (U z μ x : Matrix (Fin N) (Fin N) ℂ)) (ball 0 Z)) →
      (∀ z ∈ ball (0 : ℂ) Z, ∀ μ x, U z μ x ∈ G.complexified) →
      (∀ y ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).sites b),
        (C.cells (j + 1) hj).centre y ∈ ℓ.innerΛ (j + 1) hj →
        ∀ Y ∈ ℓ.nearDomains hj b y, ∀ z ∈ ball (0 : ℂ) Z,
        PairOn.ofCurrent (C.spacing 0) c.hG _ (U z) ∈
          pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites Y) α₀ α₁ α₀) →
      let m := ℓ.cellLayer hj b - (j + 1)
      (∀ z ∈ ball (0 : ℂ) Z, 2 ≤ m → ∃ t ∈ Set.Ioc (0 : ℝ) 1, (C.M : ℝ) * t ≤ cD ∧
        IsSmoothPair (S := C.toScales) G (j + 1) βd ((C.L : ℝ) ^ m)⁻¹ t β'
          (PairOn.ofCurrent (C.spacing 0) c.hG (ℓ.lowerCellCube hj b) (U z))) →
      (∀ z ∈ ball (0 : ℂ) Z, m < 2 →
        ∀ y ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).sites b),
        ∀ x, T.cutoff (j + 1) x ≠ 0 → (C.cells (j + 1) hj).hat y x ≠ 0 →
        ∀ μ ν : Fin 4, μ < ν →
        ‖((plaq (U z) μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
          (1 / 2) / ((C.cells (j + 1) hj).side : ℝ) ^ 2) →
      let B := max (CD * E₀ * (C.M : ℝ) ^ 4)
        ((2 * (E₀ * PolymerGrid.D7) + |D.β (j + 1)| * 24) * (C.L : ℝ) ^ (4 + β'))
      let V := fun z ↦ T.cellTerm D ℓ (C.spacing 0) c.hG hj b (U z)
      ‖V 1 - V 0‖ ≤ 2 * (B * (C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β')) / Z := by
  obtain ⟨Mc,H⟩ := exists_norm_smooth_cellTerm hsimple hL
  refine ⟨Mc,?_⟩
  intro P₀ hP₀ βd hβd Br mc eM hMc α₀ α₁ κ hα₀ hα₁ hκ K₉
  obtain ⟨cD,hcD,H'⟩ := H hP₀ hβd Br mc eM hMc hα₀ hα₁ hκ K₉
  refine ⟨cD,hcD,?_⟩
  intro β' hβ'
  obtain ⟨CD,HC⟩ := H' β' hβ'
  refine ⟨CD,?_⟩
  intro C hCL hCe c hK Pp hp n j ℓ hj P T D E₀ hE₀ hk hs hφ hE hcov ℓr hℓr hℓs href
    b Z hZ U ha hc hm m hsm hpl B V
  have hL₁ : (1 : ℝ) ≤ C.L := Nat.one_le_cast.2 C.L_pos
  have hL₀ := one_pos.trans_le hL₁
  have hv (z : ℂ) (hz : z ∈ ball 0 Z) :
      ‖V z‖ ≤ B * (C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β') := by
    rcases le_or_gt 2 m with hge | hlt
    · obtain ⟨t,ht,htc,hrep⟩ := hsm z hz hge
      have hb : j + 1 + 2 ≤ ℓ.cellLayer hj b := by unfold m at hge; omega
      refine (HC C hCL hCe c hK Pp hp hj T D hs hφ hE hcov hℓr hℓs href t ht htc b hb
        (U z) (hc z hz) hrep).trans ?_
      have he : CD * E₀ * (C.M : ℝ) ^ 8 = CD * E₀ * (C.M : ℝ) ^ 4 * C.M ^ 4 := by ring
      rw [he]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
    · have h₇ := PolymerGrid.D7_pos
      refine (norm_shallow_cellTerm hE hk hE₀ hφ (C.spacing 0) c.hG
        (fun y hy hy' Y hY ↦ ⟨hm y hy hy' Y hY z hz,
          PairOn.trivial_mem_pairSpace hα₀.le hα₁.le hα₀.le⟩) (hpl z hz hlt)).trans ?_
      rw [Real.inv_rpow (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity),
        mul_comm ((C.M : ℝ) ^ 4), mul_right_comm]
      have hp' : ((C.L : ℝ) ^ m) ^ (4 + β') ≤ (C.L : ℝ) ^ (4 + β') :=
        Real.rpow_le_rpow (by positivity)
          ((pow_le_pow_right₀ hL₁ (show m ≤ 1 by omega)).trans_eq (pow_one _))
          (by linarith only [hβ'.1])
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hp' (by positivity)).trans (le_max_right _ _)) (by positivity)
  refine norm_change_on_disc hZ
    (analyticOnNhd_bodyCell isOpen_ball (C.spacing 0) c.hG T hE ha hc hm) ?_
  intro z hz
  rw [two_mul]
  exact (norm_sub_le ..).trans (add_le_add (hv z hz) (hv 0 (mem_ball_self (one_pos.trans hZ))))

end LumpedOscillation

end CoreLean.WilsonLoop

end
