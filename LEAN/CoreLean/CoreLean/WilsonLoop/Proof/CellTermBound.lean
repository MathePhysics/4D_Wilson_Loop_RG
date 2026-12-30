module

public import CoreLean.WilsonLoop.Core.LabelInterior
public import CoreLean.WilsonLoop.Core.RealPairSpace
public import CoreLean.WilsonLoop.Core.ThirdConfigRegular
public import CoreLean.WilsonLoop.Core.TreatedCoupling
public import CoreLean.WilsonLoop.Proof.RegularValues

/-!
# The cell terms at a field which is regular inside a set

Core (`BALABAN_CORE.tex`), the proof of `prop:lumped-real`, "The terms attached to `Z`": the regular terms of the scales below the order of the density which are read in the body of a
component are read at the first configuration `c₁` of the chain of the body.  This configuration is defined on the body only, and it is regular there with a constant which is not a
threshold of the couplings but a multiple of `a_⋆`.  Here `U` is any field with values in `G` which is regular inside a set `Y`, at the points of `Ω_i` in the unit `a_i` with a small
constant, at a distance of one cube of `π_i` from the complement of `Y` (`Label.IsRegularInside`).  For such a field the cell term `T_□` of a cell of the scale `j` in the layer `i` is at most
`B(β') M⁴ h^{4+β'}`, `h = a_j / a_i`, and the far terms at a base point of the cell are together at most `B(β') h^{4+β'}` (`exists_norm_cellTerm_le`).
The configuration `c₁` satisfies the hypothesis on the body with the constant `2B₃a_⋆` (`Label.AreSmallOld.IsWilsonTailAt.isRegularInside`).  For the scale `n` itself, whose terms the core treats one by one, there are the bounds of any
part of the regular terms at a base point and of the action of the coupling there; they are used with `Y` the whole lattice, at the background of the label, whose restriction to the body `c₁` is at the new background (`prop:chain-real`).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices RetainedSmallField Blocks CubeGrid _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n j : ℕ} {ℓ : Label C n} {hj : j ≤ C.k}

/-- **The field `U` is regular inside the set `Y`**: on every set of points of `Ω_i`, `1 ≤ i ≤ n`, at a distance of at least `Ma_i` from the complement of `Y`, its plaquettes and its current
have the bounds of `𝔘(α)` in the unit `a_i` (Core `eq:plaquette-regular`). -/
def Label.IsRegularInside (ℓ : Label C n) (hG : G.LieInput) (Y : Finset (Site C.size)) (α : ℝ) (U : GField G C.size) : Prop :=
  ∀ i, 1 ≤ i → i ≤ n → ∀ S ⊆ ℓ.Ω i, (∀ x ∈ S, ∀ y ∉ Y, C.M * C.L ^ i ≤ dinf x y) →
    (∀ p ∈ plaquettesIn S, (plaqDev U p : ℝ) ≤ α * (C.spacing 0 / C.spacing i) ^ 2) ∧
      ∀ b ∈ innerBondsIn S, ‖current (C.spacing 0 : ℂ) hG U.toConfig b.1 b.2‖ ≤ α / C.spacing i ^ 3

/-- A field which is regular inside `Y` is regular near a cell of the layer `i ≥ 2` at a distance of at least `Ma_n` from the complement of `Y`. -/
theorem Label.IsRegularInside.isRegularNearCell {hG : G.LieInput} {Y : Finset (Site C.size)} {α : ℝ} {U : GField G C.size} (h : ℓ.IsRegularInside hG Y α U) (hL : 13 ≤ C.L)
    {b : (C.pi j hj).Idx} (hb : 2 ≤ ℓ.cellLayer hj b) (hY : ∀ y ∉ Y, C.M * C.L ^ n ≤ dinf ((C.pi j hj).centre b) y) : ℓ.IsRegularNearCell hj hG b α U := by
  have hin : ℓ.cellLayer hj b ≤ n := ℓ.topLayer_le _
  refine h _ (by omega) (by omega) _ (Label.siteBox_centre_subset_Ω hb) fun x hx y hy => ?_
  have h1 := hY y hy
  have h2 := mem_siteBox.1 hx
  have h3 := dinf_triangle ((C.pi j hj).centre b) x y
  rw [dinf_comm] at h2
  have h4 : 13 * (C.M * C.L ^ (ℓ.cellLayer hj b - 1)) ≤ C.M * C.L ^ n :=
    calc 13 * (C.M * C.L ^ (ℓ.cellLayer hj b - 1)) ≤ C.L * (C.M * C.L ^ (ℓ.cellLayer hj b - 1)) := Nat.mul_le_mul_right _ hL
      _ = C.M * C.L ^ (ℓ.cellLayer hj b - 1 + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos (by omega))
  omega

/-- **A configuration which is regular for the sequence of the label localised to `Y` is regular inside `Y`**: the domain of the index `i` of the localised sequence contains the points of `Ω_i`
at a distance of at least `4M_c a_i ≤ Ma_i` from the complement of `Y`. -/
theorem Label.isRegularInside_of_mem_regularFields (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G) {Y : Finset (Site C.size)} {α : ℝ} {U : GField G C.size}
    (hU : SupportField.restrict (Y ∩ ℓ.supportPlus) U ∈ regularFields (ℓ.labelSeqOn 𝔟 Y) (Y ∩ ℓ.supportPlus) 𝔟.hG α) : ℓ.IsRegularInside 𝔟.hG Y α U := by
  intro i hi hin S hS hY
  have hik : i ≤ C.k := hin.trans ℓ.ord_le
  obtain ⟨h1, h2⟩ := (restrict_mem_regularFields_iff U).1 hU
  have hpos : 0 < C.M * C.L ^ i := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  have hSY : S ⊆ Y ∩ ℓ.supportPlus := fun x hx => by
    refine mem_inter.2 ⟨by_contra fun hxY => ?_, ℓ.support_subset_supportPlus (ℓ.Ω_one_subset_support (hi.trans hin) (ℓ.toDomainSeq.Ω_anti hi (hS hx)))⟩
    have := hY x hx x hxY
    rw [dinf_self] at this
    omega
  have hSΩ : S ⊆ (ℓ.labelSeqOn 𝔟 Y).Ω i := by
    rw [Label.labelSeqOn, DomainSeq.localisedSeq_Ω_of_le hin]
    refine subset_inter hS (subset_minimalDomain_of_distGE (Nat.add_le_add 𝔟.heMc hik) fun y hy x hx => ?_)
    have h3 := hY x hx y (mem_compl.1 hy)
    rw [dinf_comm] at h3
    have h4 := minimalDepth_le_four_mul (S := C.toScales) (by omega : 11 ≤ C.L) 𝔟.M₁_le i
    have h5 : 4 * C.L ^ 𝔟.eMc * C.L ^ i < C.M * C.L ^ i := by
      refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos C.L_pos _)
      have h6 : C.L ^ (𝔟.eMc + 2) ≤ C.M := Nat.pow_le_pow_right C.L_pos 𝔟.eMc_add_two_le
      rw [pow_add] at h6
      have h7 : 0 < C.L ^ 𝔟.eMc := pow_pos C.L_pos _
      have h8 : 4 < C.L ^ 2 := by
        have := Nat.mul_le_mul hL hL
        rw [pow_two]
        omega
      calc 4 * C.L ^ 𝔟.eMc < C.L ^ 2 * C.L ^ 𝔟.eMc := Nat.mul_lt_mul_of_pos_right h8 h7
        _ = C.L ^ 𝔟.eMc * C.L ^ 2 := mul_comm _ _
        _ ≤ _ := h6
    omega
  exact ⟨fun p hp => h1 i hik p (plaquettesIn_mono (subset_inter hSY hSΩ) hp),
    fun b hb => h2 i hik b (innerBondsIn_mono hSY hb) (bondsIn_mono hSΩ (innerBondsIn_subset_bondsIn _ hb))⟩

/-- **The first configuration of the body of a component is regular inside the body** with the constant `2B₃a_⋆` (Core `lem:wilson-tail`, `prop:lumped-real`). -/
theorem Label.AreSmallOld.IsWilsonTailAt.isRegularInside [NeZero N] [CompactSpace G.carrier] {Pr : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld Pr 𝒳}
    {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G} {K' : MinimiserConstants G 𝔟.r C.L} (h𝔟 : 𝔟.IsOfMinimiser K') (hK' : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG) {X : Finset (C.pi n ℓ.ord_le).Idx} {a b s : ℝ}
    {F c₁ c₃ c₀ U₀ Uₙ : GField G C.size} {V₁ V₀ : Data G C.toScales} {V : GField G (C.cellNum n)} {body full box free : Config N C.size}
    (h : h𝒳.IsWilsonTailAt hL 𝔟 X a b s F c₁ c₃ c₀ U₀ Uₙ V₁ V₀ V body full box free) (ha : 0 ≤ a) (haa : 2 * a ≤ 𝔟.a₁v) :
    ℓ.IsRegularInside 𝔟.hG (ℓ.bodyDomain X 0) (K'.B₃ * (2 * a)) c₁ :=
  Label.isRegularInside_of_mem_regularFields hL 𝔟 ((h𝔟.minimiserHyp_labelSeqOn hK' (ℓ := ℓ) (𝔟.isUnion_grid_of_isUnion_pi (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 0)))).minimalOrbit.mem_regularFields_of_isMinimal
    (by positivity) haa h.innerData.regular_left h.body_min)

variable {P : Type*}

/-- **The cell term of a cell of a layer `i ≥ j + 2` is the local part of its sum**: the base points of the cell lie in `Λ_j^{∼-1}`, and the cut-off function equals one near them. -/
theorem TermAction.cellTerm_eq_localCellSum (T : TermAction N C P) (D : DensityCouplings N C) (hs : ℓ.Separated) (hj₁ : 1 ≤ j) (hφ : ℓ.IsCutoff j hj (T.cutoff j)) (hG : G.LieInput)
    {b : (C.pi j hj).Idx} (hb : j + 2 ≤ ℓ.cellLayer hj b) (U : Config N C.size) :
    T.cellTerm D ℓ (C.spacing 0 : ℂ) hG hj b U = (D.E j hj).localCellSum (C.spacing 0) hG (D.β j) ℓ b U := by
  have hin : ℓ.cellLayer hj b ≤ n := ℓ.topLayer_le _
  have hinner : ∀ x, dinf x ((C.pi j hj).centre b) ≤ 27 * C.M * C.L ^ (j + 1) → x ∈ ℓ.innerΛ j hj := fun x hx =>
    hs.Ω_succ_subset_innerΛ hj₁ (by omega) (ℓ.mem_Ω_of_dinf_le (i := j + 1) (by omega) (ℓ.toDomainSeq.Ω_anti hb Label.centre_mem_Ω_cellLayer) hx)
  have h1 : (C.pi j hj).side ≤ C.M * C.L ^ (j + 1) := by
    rw [CubeSystem.pi_side]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos j.le_succ)
  have h2 : (C.cells j hj).side ≤ C.M * C.L ^ (j + 1) := by
    rw [Scales.cells_side]
    exact (Nat.pow_le_pow_right C.L_pos j.le_succ).trans (Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _))
  have h3 : 2 * (C.M * C.L ^ (j + 1)) ≤ 27 * C.M * C.L ^ (j + 1) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_right _ (by norm_num)
  refine sum_congr rfl fun z hz => ?_
  have hzb : dinf ((C.cells j hj).centre z) ((C.pi j hj).centre b) ≤ (C.pi j hj).side :=
    (mem_siteBox.1 (CubeGrid.sites_subset_siteBox b (mem_pointsIn.1 hz))).trans (by omega)
  rw [ite_eq_left (hinner _ (by omega)), ite_eq_left hb]
  have hw : T.cutoff j * (C.cells j hj).hat z = (C.cells j hj).hat z := funext fun x => by
    by_cases hx : (C.cells j hj).hat z x = 0
    · rw [Pi.mul_apply, hx, mul_zero]
    · have h4 := (dinf_lt_of_hat_ne_zero hx).le
      have h5 := dinf_triangle x ((C.cells j hj).centre z) ((C.pi j hj).centre b)
      rw [Pi.mul_apply, hφ.eq_one x (hinner x (by omega)), one_mul]
  rw [hw]
  simp only [PairOn.ofCurrent_one]

/-- The action with a weight at most the function `h_z` of a base point, at plaquettes of at most `a ≤ 1/2` in the unit of the cell. -/
theorem norm_weightedAction_mul_hat_le [NeZero N] {m : ℕ} [NeZero m] {c : CubeGrid m} {z : c.Idx} {U : Config N m} {φ : Site m → ℝ} (hφ : ∀ x, 0 ≤ φ x) (hφ' : ∀ x, φ x ≤ 1) {a : ℝ}
    (ha₀ : 0 ≤ a) (ha : a ≤ 1 / 2) (hU : ∀ x, φ x ≠ 0 → c.hat z x ≠ 0 → ∀ μ ν : Fin 4, μ < ν →
      ‖((plaq U μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a / (c.side : ℝ) ^ 2) :
    ‖weightedAction (φ * c.hat z) U‖ ≤ 96 * a ^ 2 := by
  have hs : (1 : ℝ) ≤ c.side := by exact_mod_cast c.side_pos
  refine (norm_weightedAction_le_sum_sq (t := fun _ => a / (c.side : ℝ) ^ 2) (fun x => ?_) (fun x _ => (div_le_self ha₀ (one_le_pow₀ hs)).trans ha)
    fun x hx => hU x (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hx)).trans ?_
  · change |φ x * c.hat z x| ≤ 1
    rw [abs_of_nonneg (mul_nonneg (hφ x) (hat_nonneg z x))]
    exact mul_le_one₀ (hφ' x) (hat_nonneg z x) (hat_le_one z x)
  · rw [sum_const, nsmul_eq_mul]
    have h1 : (#{x | (φ * c.hat z) x ≠ 0} : ℝ) ≤ (2 * c.side) ^ 4 := by
      exact_mod_cast (card_le_card fun x hx => mem_filter.2 ⟨mem_univ x, right_ne_zero_of_mul (mem_filter.1 hx).2⟩).trans (card_filter_hat_ne_zero_le z)
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    have h2 : (c.side : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- **The terms of the lower scales at a field which is regular inside a set** (Core `prop:lumped-real`, "The terms attached to `Z`"; `eq:theorem-two` for one cell): beyond a block size there
are a number `ᾱ > 0` and a function `B` of the exponent such that for a formed label of the order `n`, a scale `j ≤ n`, and a field `U` which is regular inside `Y` with the constant `ᾱ`, a
cell term of the scale `j` at a distance of at least `Ma_n` and `2Ma_j` from the complement of `Y` is at most `B(β') M⁴ h^{4+β'}`, `h = a_j/a_i` with the layer `i` of the cell, and the far terms at a base
point of a cell, with domains at a distance of at least `2Ma_j` from the complement of `Y`, are together at most `B(β') h^{4+β'}`; any part of the terms at a base
point, and the action of the coupling there, are at most `B(β')`. -/
theorem exists_norm_cellTerm_le [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L) {h : ℕ} (hLh : L = 2 * h + 1) (hh : 1 ≤ h) :
    ∃ Mc m₀ : ℕ, ∀ {P₀ : DerivedConstants G.lieInput_of_compactSpace L}, P₀.Good → PairGridGood G G.lieInput_of_compactSpace G.isClosed_mats G.isConnected_carrier h hh P₀ →
    ∀ {βd : ℝ}, βd ≤ P₀.βb → ∀ (Br : ℝ) (mc eM : ℕ), Mc ≤ L ^ mc → m₀ ≤ eM →
    ∀ {α₀ α₁ κ E₀ : ℝ}, 0 < α₀ → 0 < α₁ → polarisationKappa ≤ κ → 0 < E₀ → ∀ K₉ : ℝ, ∃ (ᾱ : ℝ) (B : ℝ → ℝ), 0 < ᾱ ∧ (∀ β', 0 ≤ B β') ∧
      ∀ C : CubeSystem, C.L = L → C.eM = eM → ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.HasNumbers P₀ βd Br mc → ∀ {n : ℕ} (ℓ : Label C n), ℓ.Formation → ℓ.Separated → (∀ i ≤ n, 24 ≤ C.R i) →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k), j + 1 ≤ n → ∀ {P : Type} (T : TermAction N C P) (D : DensityCouplings N C),
        (D.E (j + 1) hj).IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀) E₀ κ →
        c.IsCovariantFamily hj (D.E (j + 1) hj) → ℓ.IsCutoff (j + 1) hj (T.cutoff (j + 1)) →
      ∀ {ℓr : ℝ}, 32 * (C.M : ℝ) * C.L ^ C.k ≤ ℓr → ℓr ≤ C.size → c.IsRefCoeff K₉ ℓr hj (D.E (j + 1) hj) E₀ (D.β (j + 1)) →
      ∀ {Y : Finset (Site C.size)} {U : GField G C.size}, ℓ.IsRegularInside c.hG Y ᾱ U → ∀ (b : (C.pi (j + 1) hj).Idx), ∀ β' ∈ Set.Ioc 0 βd,
        ((∀ x ∈ ℓ.lowerCellCube hj b, ∀ y ∉ Y, C.M * C.L ^ n ≤ dinf x y ∧ 2 * (C.M * C.L ^ (j + 1)) ≤ dinf x y) →
          ‖T.cellTerm D ℓ (C.spacing 0 : ℂ) c.hG hj b U.toConfig‖ ≤ B β' * (C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ (ℓ.cellLayer hj b - (j + 1)))⁻¹ ^ (4 + β')) ∧
        (∀ z, ∀ s ⊆ ℓ.farDomains hj b z, (∀ X ∈ s, ∀ x ∈ (C.pi (j + 1) hj).unionSites X, ∀ y ∉ Y, 2 * (C.M * C.L ^ (j + 1)) ≤ dinf x y) →
          ‖∑ X ∈ s, (D.E (j + 1) hj X (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG _ U.toConfig) z - D.E (j + 1) hj X (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG _ 1) z)‖ ≤
            B β' * ((C.L : ℝ) ^ (ℓ.cellLayer hj b - (j + 1)))⁻¹ ^ (4 + β')) ∧
        (∀ z, ∀ s ⊆ ℓ.baseDomains hj z, (∀ X ∈ s, ∀ x ∈ (C.pi (j + 1) hj).unionSites X, ∀ y ∉ Y, 2 * (C.M * C.L ^ (j + 1)) ≤ dinf x y) →
          ‖∑ X ∈ s, (D.E (j + 1) hj X (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG _ U.toConfig) z - D.E (j + 1) hj X (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG _ 1) z)‖ ≤ B β') ∧
        ∀ z, (∀ x, (C.cells (j + 1) hj).hat z x ≠ 0 → ∀ μ ν : Fin 4, μ < ν → ∀ y ∈ plaqCorners x μ ν, ∀ y' ∉ Y, C.M * C.L ^ (j + 1) ≤ dinf y y') →
          ‖(D.β (j + 1) : ℂ) * weightedAction (T.cutoff (j + 1) * (C.cells (j + 1) hj).hat z) U.toConfig‖ ≤ B β' := by
  obtain ⟨Mc, m₀, hcell⟩ := exists_hasLocalCellBound hsimple hL
  obtain ⟨m₂, hpair⟩ := exists_ofCurrent_mem_pairSpace (G := G) (by omega : 28 ≤ L) hLh hh
  refine ⟨Mc, max m₀ m₂, ?_⟩
  intro P₀ hP₀ hpg βd hd Br mc eM hMc hm α₀ α₁ κ E₀ hα₀ hα₁ hκ hE₀ K₉
  obtain ⟨Cβ, ᾱ₁, B₁, hCβ, hᾱ₁, hB₁, hcell⟩ := hcell hP₀ hd Br mc eM hMc ((le_max_left _ _).trans hm) hα₀ hα₁ hκ hE₀ K₉
  obtain ⟨τ, hτ, hpair⟩ := hpair hP₀ hpg eM ((le_max_right _ _).trans hm) Br hα₀ hα₁
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hκC : kappaC < κ := by
    unfold polarisationKappa at hκ
    unfold kappaC
    linarith only [hκ]
  have hb0 : 0 ≤ Cβ * E₀ := by positivity
  have htail := regularTailBound_nonneg L hE₀.le hκC
  obtain ⟨ᾱ, hᾱ⟩ : ∃ ᾱ, ᾱ = min ᾱ₁ (min τ (1 / (2 * (Real.sqrt N + 1)))) := ⟨_, rfl⟩
  have hᾱ0 : 0 < ᾱ := hᾱ ▸ lt_min hᾱ₁ (lt_min hτ (by positivity))
  have hᾱτ : ᾱ ≤ τ := hᾱ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hᾱN : Real.sqrt N * ᾱ ≤ 1 / 2 := by
    have h1 : ᾱ ≤ 1 / (2 * (Real.sqrt N + 1)) := hᾱ ▸ (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith only [h1, hᾱ0]
  refine ⟨ᾱ, fun β' => B₁ β' + regularTailBound L E₀ κ + 24 * (Cβ * E₀) * (L : ℝ) ^ 5 + 2 * E₀ * PolymerGrid.D7, hᾱ0, fun β' => ?_, ?_⟩
  · have h1 := (by positivity : 0 ≤ 24 * (Cβ * E₀)).trans (hB₁ β')
    have h2 := PolymerGrid.D7_pos
    positivity
  intro C hCL hCe c hK Pp hp n ℓ hf hs hR j hj hjn P T D hE hcov hφ ℓr hℓr hℓs href Y U hU b β' hβ'
  subst hCL
  have hB₁0 : 0 ≤ B₁ β' := (by positivity : 0 ≤ 24 * (Cβ * E₀)).trans (hB₁ β')
  have hβd1 : βd < 1 := hp.βd_eq ▸ Pp.βd_lt_one
  have hM0 : (0 : ℝ) ≤ C.M := Nat.cast_nonneg _
  obtain ⟨hβb, hcell⟩ := hcell C rfl hCe c hK Pp hp ℓ hj _ hE hℓr hℓs href
  obtain ⟨x₅, hx₅⟩ : ∃ x₅, x₅ = ((C.L : ℝ) ^ (ℓ.cellLayer hj b - (j + 1)))⁻¹ := ⟨_, rfl⟩
  have hx0 : 0 < x₅ := hx₅ ▸ by positivity
  have hx1 : x₅ ≤ 1 := hx₅ ▸ inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  have hx45 : x₅ ^ 5 ≤ x₅ ^ (4 + β') := by
    rw [← Real.rpow_ofNat]
    exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith only [hβ'.2, hβd1])
  have hD7 := PolymerGrid.D7_pos
  have hL5 : 1 ≤ (C.L : ℝ) ^ 5 := one_le_pow₀ hL1
  -- the pairs of the field lie in the spaces
  have hmem : ∀ X : Finset (C.pi (j + 1) hj).Idx, (C.pi (j + 1) hj).unionSites X ⊆ ℓ.Λ (j + 1) → (∀ x ∈ (C.pi (j + 1) hj).unionSites X, ∀ y ∉ Y, 2 * (C.M * C.L ^ (j + 1)) ≤ dinf x y) →
      PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG _ U.toConfig ∈ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀ := fun X hXΛ hXY => by
    obtain ⟨W, hW⟩ : ∃ W : Finset (Site C.size), ∀ y, y ∈ W ↔ ∃ x ∈ (C.pi (j + 1) hj).unionSites X, dinf x y ≤ C.M * C.L ^ (j + 1) := by
      classical
      exact ⟨univ.filter fun y => ∃ x ∈ (C.pi (j + 1) hj).unionSites X, dinf x y ≤ C.M * C.L ^ (j + 1), fun y => by simp⟩
    obtain ⟨h1, h2⟩ := hU (j + 1) j.succ_pos hjn W (fun y hy => by
      obtain ⟨x, hx, hxy⟩ := (hW y).1 hy
      exact hf.mem_Ω_of_dinf_le hR hjn (hXΛ hx) (by omega)) fun y hy y' hy' => by
      obtain ⟨x, hx, hxy⟩ := (hW y).1 hy
      have h3 := hXY x hx y' hy'
      have h4 := dinf_triangle x y y'
      omega
    have ha := C.spacing_pos (j + 1)
    exact hpair C rfl hCe Pp hp.sameNumbers hp.Br_eq hj (fun x hx y hy => (hW y).2 ⟨x, hx, hy⟩) (fun p hp => (h1 p hp).trans (by gcongr)) fun b hb => (h2 b hb).trans (by gcongr)
  -- the sums over domains beyond the reach of the cell
  have hsum : ∀ z, ∀ s ⊆ ℓ.baseDomains hj z, (∀ X ∈ s, (ℓ.cellReach hj b : ℝ) ≤ (C.pi (j + 1) hj).linSize X) →
      (∀ X ∈ s, ∀ x ∈ (C.pi (j + 1) hj).unionSites X, ∀ y ∉ Y, 2 * (C.M * C.L ^ (j + 1)) ≤ dinf x y) →
      ‖∑ X ∈ s, (D.E (j + 1) hj X (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG _ U.toConfig) z - D.E (j + 1) hj X (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG _ 1) z)‖ ≤
        regularTailBound C.L E₀ κ * x₅ ^ (4 + β') := fun z s hsb hsD hsY => by
    rw [sum_sub_distrib]
    have h1 := hE.norm_sum_baseDomains_le (a := C.spacing 0) (hG := c.hG) hκC.le hE₀.le (V := U.toConfig) (fun X hX => hmem X (mem_filter.1 (hsb hX)).2.2 (hsY X hX)) hsb hsD
    have h2 := hE.norm_sum_baseDomains_le (a := C.spacing 0) (hG := c.hG) hκC.le hE₀.le (V := 1) (fun X _ => by
      rw [PairOn.ofCurrent_one]
      exact PairOn.trivial_mem_pairSpace hα₀.le hα₁.le hα₀.le) hsb hsD
    have h3 := ℓ.exp_neg_cellReach_le (sub_pos.2 hκC) hj b
    rw [← hx₅] at h3
    refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
    calc E₀ * Real.exp (-((κ - kappaC) * ℓ.cellReach hj b)) * PolymerGrid.D7 + E₀ * Real.exp (-((κ - kappaC) * ℓ.cellReach hj b)) * PolymerGrid.D7 =
          2 * (E₀ * Real.exp (-((κ - kappaC) * ℓ.cellReach hj b)) * PolymerGrid.D7) := by ring
      _ ≤ 2 * (E₀ * ((8 * (C.L : ℝ)) ^ 5 * polyExpSup 5 (κ - kappaC) * x₅ ^ 5) * PolymerGrid.D7) := by gcongr
      _ = regularTailBound C.L E₀ κ * x₅ ^ 5 := by
        unfold regularTailBound
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx45 htail
  -- the action of the coupling at a base point
  have hact : ∀ z, (∀ x, (C.cells (j + 1) hj).hat z x ≠ 0 → ∀ μ ν : Fin 4, μ < ν → ∀ y ∈ plaqCorners x μ ν, ∀ y' ∉ Y, C.M * C.L ^ (j + 1) ≤ dinf y y') →
      ‖(D.β (j + 1) : ℂ) * weightedAction (T.cutoff (j + 1) * (C.cells (j + 1) hj).hat z) U.toConfig‖ ≤ 24 * (Cβ * E₀) := fun z hz => by
    have h2 : ‖weightedAction (T.cutoff (j + 1) * (C.cells (j + 1) hj).hat z) U.toConfig‖ ≤ 96 * (Real.sqrt N * ᾱ) ^ 2 := by
      refine norm_weightedAction_mul_hat_le hφ.nonneg hφ.le_one (by positivity) hᾱN fun x hx hx' μ ν hμν => ?_
      have hxΛ : x ∈ ℓ.Λ (j + 1) := by_contra fun h => hx (hφ.eq_zero x h)
      obtain ⟨h3, -⟩ := hU (j + 1) j.succ_pos hjn (plaqCorners x μ ν) (fun y hy => by
        refine hf.mem_Ω_of_dinf_le hR hjn hxΛ ((dinf_le_one_of_mem_plaqCorners hμν.ne (mem_plaqCorners_self x μ ν) hy).trans ?_)
        have : 0 < C.M * C.L ^ (j + 1) := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
        omega) fun y hy y' hy' => hz x hx' μ ν hμν y hy y' hy'
      have h4 := h3 (x, μ, ν) (mem_plaquettesIn.2 ⟨hμν, subset_rfl⟩)
      refine (norm_plaq_sub_one_le_sqrt_mul_plaqDev U (x, μ, ν)).trans ((mul_le_mul_of_nonneg_left h4 hN).trans_eq ?_)
      have h5 := C.toScales.spacing_zero_div_sq_mul_pow (j + 1)
      have h6 : ((C.L : ℝ) ^ 2) ^ (j + 1) = ((C.L : ℝ) ^ (j + 1)) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
      rw [h6] at h5
      rw [Scales.cells_side, Nat.cast_pow, eq_div_iff (by positivity), ← mul_assoc, mul_assoc, h5, mul_one]
    have h5 : |D.β (j + 1)| * ‖weightedAction (T.cutoff (j + 1) * (C.cells (j + 1) hj).hat z) U.toConfig‖ ≤ 24 * (Cβ * E₀) :=
      calc _ ≤ Cβ * E₀ * (96 * (1 / 2) ^ 2) := mul_le_mul hβb (h2.trans (by gcongr)) (norm_nonneg _) hb0
        _ = _ := by ring
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact h5
  have hxp : 0 ≤ x₅ ^ (4 + β') := by positivity
  rw [← hx₅]
  have hb24 : 0 ≤ 24 * (Cβ * E₀) := by positivity
  have hbL : 24 * (Cβ * E₀) ≤ 24 * (Cβ * E₀) * (C.L : ℝ) ^ 5 := le_mul_of_one_le_right hb24 hL5
  have hE7 : 0 ≤ 2 * E₀ * PolymerGrid.D7 := by positivity
  refine ⟨fun hbY => ?_, fun z s hs' hsY => (hsum z s (hs'.trans (filter_subset _ _)) (fun X hX => (not_le.1 (mem_filter.1 (hs' hX)).2).le) hsY).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hb24, hbL, hB₁0, hE7]) hxp), fun z s hsb hsY => ?_, fun z hz => (hact z hz).trans (by linarith only [hbL, hB₁0, hE7, htail])⟩
  swap
  · rw [sum_sub_distrib]
    have hs0 : ∀ X ∈ s, (0 : ℝ) ≤ (C.pi (j + 1) hj).linSize X := fun X _ => linSize_nonneg X
    have h1 := hE.norm_sum_baseDomains_le (a := C.spacing 0) (hG := c.hG) hκC.le hE₀.le (V := U.toConfig) (fun X hX => hmem X (mem_filter.1 (hsb hX)).2.2 (hsY X hX)) hsb hs0
    have h2 := hE.norm_sum_baseDomains_le (a := C.spacing 0) (hG := c.hG) hκC.le hE₀.le (V := 1) (fun X _ => by
      rw [PairOn.ofCurrent_one]
      exact PairOn.trivial_mem_pairSpace hα₀.le hα₁.le hα₀.le) hsb hs0
    rw [mul_zero, neg_zero, Real.exp_zero, mul_one] at h1 h2
    exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans (by linarith only [hb24, hbL, hB₁0, htail]))
  have hcb : (C.pi (j + 1) hj).centre b ∈ ℓ.lowerCellCube hj b := mem_siteBox.2 (by rw [dinf_self]; exact Nat.zero_le _)
  rcases le_or_gt (j + 1 + 2) (ℓ.cellLayer hj b) with hge | hlt
  · -- the later layers
    have hnear := hU.isRegularNearCell (by omega) (hj := hj) (b := b) (by omega) fun y hy => (hbY _ hcb y hy).1
    have hαle : ᾱ ≤ ᾱ₁ := hᾱ ▸ min_le_left _ _
    have ha := C.spacing_pos (ℓ.cellLayer hj b - 1)
    have h1 := hcell hcov b U (fun h => absurd h hge.not_gt) (fun _ => ⟨fun q hq => (hnear.1 q hq).trans (by gcongr), fun q hq => (hnear.2 q hq).trans (by gcongr)⟩) β' hβ'
    rw [T.cellTerm_eq_localCellSum D hs j.succ_pos hφ c.hG hge]
    refine h1.norm_localCellSum_le.trans ?_
    rw [← hx₅]
    gcongr
    linarith only [hb24, hbL, htail, hE7]
  · -- the first two layers
    have hh1 : 1 ≤ (C.L : ℝ) ^ 5 * x₅ ^ (4 + β') := by
      obtain ⟨e, he⟩ : ∃ e, e = ℓ.cellLayer hj b - (j + 1) := ⟨_, rfl⟩
      have he1 : e ≤ 1 := by omega
      rw [hx₅, ← he]
      have h2 : ((C.L : ℝ) ^ e) ^ (4 + β') ≤ (C.L : ℝ) ^ 5 := by
        calc ((C.L : ℝ) ^ e) ^ (4 + β') ≤ (C.L : ℝ) ^ (4 + β') :=
              Real.rpow_le_rpow (by positivity) ((pow_le_pow_right₀ hL1 he1).trans_eq (pow_one _)) (by linarith only [hβ'.1])
          _ ≤ (C.L : ℝ) ^ (5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hβ'.2, hβd1])
          _ = _ := by exact_mod_cast Real.rpow_natCast (C.L : ℝ) 5
      rw [Real.inv_rpow (by positivity), ← div_eq_mul_inv, one_le_div (by positivity)]
      exact h2
    have hreach : ℓ.cellReach hj b = 0 := by rw [Label.cellReach, ite_eq_right (by omega)]
    have hcard : #((C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).sites b)) = C.M ^ 4 := by
      rw [← CubeGrid.unionSites_singleton, CubeGrid.card_pointsIn_unionSites (C.cells_side_dvd_pi hj), card_singleton, one_mul, CubeSystem.pi_side, Scales.cells_side,
        Nat.mul_div_cancel _ (pow_pos C.L_pos _)]
    unfold TermAction.cellTerm
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ((B₁ β' + regularTailBound C.L E₀ κ + 24 * (Cβ * E₀) * (C.L : ℝ) ^ 5 + 2 * E₀ * PolymerGrid.D7) * x₅ ^ (4 + β')) fun z hz => ?_).trans_eq ?_)
    swap
    · rw [hcard, nsmul_eq_mul, Nat.cast_pow]
      ring
    have hzb := mem_pointsIn.1 hz
    have h1 : ‖if (C.cells (j + 1) hj).centre z ∈ ℓ.innerΛ (j + 1) hj then ∑ X ∈ ℓ.nearDomains hj b z, (D.E (j + 1) hj X (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG _ U.toConfig) z -
        D.E (j + 1) hj X (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG _ 1) z) else 0‖ ≤ regularTailBound C.L E₀ κ * x₅ ^ (4 + β') := by
      split_ifs
      · refine hsum z _ (filter_subset _ _) (fun X _ => ?_) fun X hX x hx y hy => (hbY x (Label.unionSites_subset_lowerCellCube hzb hX hx) y hy).2
        rw [hreach, Nat.cast_zero]
        exact linSize_nonneg _
      · rw [norm_zero]
        positivity
    have h8 := hact z fun x hx' μ ν hμν y hy y' hy' => by
      have := (hbY y (Label.plaqCorners_subset_lowerCellCube hzb hx' μ ν hy) y' hy').2
      omega
    refine (norm_sub_le _ _).trans ((add_le_add h1 h8).trans ?_)
    have h6 := mul_le_mul_of_nonneg_left hh1 (by positivity : 0 ≤ 24 * (Cβ * E₀))
    have h7 := mul_nonneg hB₁0 hxp
    have h9 := mul_nonneg hE7 hxp
    linarith only [h6, h7, h9]

end CoreLean.WilsonLoop

end
