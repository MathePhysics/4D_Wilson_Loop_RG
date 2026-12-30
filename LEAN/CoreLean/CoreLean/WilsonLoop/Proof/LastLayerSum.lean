module

public import CoreLean.WilsonLoop.Proof.CellTermSum

/-!
# The first family of regular terms in the layer `n` of the body of a component

Core (`BALABAN_CORE.tex`), `lem:component-cost`, "The terms of the label": in the body `𝖻_X` of a component the terms of the scales `j < n` whose cells lie in the layer `n` have together at most the
bound `C (M R_n)⁴`, since the bounds of `eq:theorem-two` decrease geometrically with `n - j`, and so have the terms of the scale `n` itself, each of which is bounded by a constant and which are
counted by their base points.  Both are read at the background of a label of the order `n`, which is regular on the whole support of the label.  The label is either the label of the term, whose
background is the third configuration of the chain at the new background (`prop:chain-real`), or the new label, for which the whole body lies in the layer `n`
(`exists_norm_sum_lastLayer_le`).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices RetainedSmallField Cubes CubeGrid Label _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : Type*}

/-- **The volume of the body of a component** is at most `(500 M R_n)⁴ a_n⁴` (Core `def:treated-components`(i)). -/
theorem Label.IsSmallOld.card_bodyDomain_le {Pr : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld Pr X) :
    #(ℓ.bodyDomain X 0) ≤ (500 * (C.M * C.R n) * C.L ^ n) ^ 4 := by
  have hu : (C.pi n ℓ.ord_le).IsUnion (ℓ.componentNbhd X 2) := (CubeGrid.isUnion_enlargeSites _ 2 _).of_dvd (C.pi_side_dvd_r _)
  have hbody : ℓ.bodyDomain X 0 ⊆ ℓ.componentNbhd X 2 := fun x hx => by
    rw [bodyDomain, enlargeSites, Cubes.enlargeIter_zero] at hx
    obtain ⟨y, hy, hyx⟩ := mem_meeting_iff_exists_cubeOf_eq.1 (mem_unionSites.1 hx)
    exact hu y hy (mem_sites.2 hyx.symm)
  refine ((card_le_card hbody).trans (hX.card_componentNbhd_le 2)).trans_eq ?_
  ring

/-- **A field which is regular for the sequence of the label on the support `W⁺`** is regular inside the whole lattice. -/
theorem Label.isRegularInside_univ_of_mem_regularFields {hG : G.LieInput} {α : ℝ} {U : GField G C.size}
    (hU : SupportField.restrict ℓ.supportPlus U ∈ regularFields ℓ.toDomainSeq ℓ.supportPlus hG α) : ℓ.IsRegularInside hG univ α U := by
  intro i hi hin S hS _
  have hik : i ≤ C.k := hin.trans ℓ.ord_le
  obtain ⟨h1, h2⟩ := (restrict_mem_regularFields_iff U).1 hU
  have hSW : S ⊆ ℓ.supportPlus := fun x hx => ℓ.support_subset_supportPlus (ℓ.Ω_one_subset_support (hi.trans hin) (ℓ.toDomainSeq.Ω_anti hi (hS hx)))
  exact ⟨fun p hp => h1 i hik p (plaquettesIn_mono (subset_inter hSW hS) hp), fun b hb => h2 i hik b (innerBondsIn_mono hSW hb) (bondsIn_mono hS (innerBondsIn_subset_bondsIn _ hb))⟩

/-- **The sum of the bounds of the cells of one layer in a set of the volume `(K a_n)⁴`** (Core `eq:theorem-two`, "The sum"): the scales `j ≤ n` give a geometric series. -/
theorem sum_cells_lastLayer_le (hk : n ≤ C.k) (hL : 2 ≤ C.L) {β' : ℝ} (hβ' : 0 < β') {K : ℕ} {Y : Finset (Site C.size)} (hK : #Y ≤ (K * C.L ^ n) ^ 4)
    {𝒮 : ∀ j : Fin n, Finset (C.pi (j + 1) (j.2.trans_le hk)).Idx} (hY : ∀ j, ∀ b ∈ 𝒮 j, (C.pi (j + 1) (j.2.trans_le hk)).sites b ⊆ Y) :
    ∑ j : Fin n, (#(𝒮 j) : ℝ) * ((C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ (n - ((j : ℕ) + 1)))⁻¹ ^ (4 + β')) ≤ 1 / (1 - (C.L : ℝ) ^ (-β')) * (K : ℝ) ^ 4 := by
  classical
  have hL1 : (1 : ℝ) < C.L := by exact_mod_cast (by omega : 1 < C.L)
  have hL0 : (0 : ℝ) < C.L := zero_lt_one.trans hL1
  obtain ⟨r, hr⟩ : ∃ r, r = (C.L : ℝ) ^ (-β') := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ Real.rpow_pos_of_pos hL0 _
  have hr1 : r < 1 := hr ▸ Real.rpow_lt_one_of_one_lt_of_neg hL1 (neg_lt_zero.2 hβ')
  rw [← hr]
  have hpow : ∀ m : ℕ, ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β') = ((C.L : ℝ) ^ m)⁻¹ ^ 4 * r ^ m := fun m => by
    have h1 : ((C.L : ℝ) ^ β') ^ m = (C.L : ℝ) ^ ((m : ℝ) * β') := by rw [← Real.rpow_mul_natCast hL0.le, mul_comm]
    rw [Real.rpow_add (by positivity), Real.rpow_ofNat, hr, Real.inv_rpow (by positivity), Real.rpow_neg hL0.le, inv_pow _ m, h1, ← Real.rpow_natCast_mul hL0.le]
  -- one scale
  have hscale : ∀ j : Fin n, (#(𝒮 j) : ℝ) * ((C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ (n - ((j : ℕ) + 1)))⁻¹ ^ (4 + β')) ≤ r ^ (n - 1 - (j : ℕ)) * (K : ℝ) ^ 4 := fun j => by
    have h1 : #(𝒮 j) * (C.M * C.L ^ ((j : ℕ) + 1)) ^ 4 ≤ (K * C.L ^ n) ^ 4 := by
      rw [← C.pi_side (j.2.trans_le hk), ← card_unionSites]
      refine (card_le_card fun x hx => ?_).trans hK
      exact hY j _ (mem_unionSites.1 hx) (mem_sites.2 rfl)
    have h2 : (#(𝒮 j) : ℝ) * ((C.M : ℝ) * (C.L : ℝ) ^ ((j : ℕ) + 1)) ^ 4 ≤ ((K : ℝ) * (C.L : ℝ) ^ n) ^ 4 := by exact_mod_cast h1
    have h3 : (C.L : ℝ) ^ n = (C.L : ℝ) ^ (n - ((j : ℕ) + 1)) * (C.L : ℝ) ^ ((j : ℕ) + 1) := by
      rw [← pow_add, Nat.sub_add_cancel j.2]
    rw [h3] at h2
    rw [hpow, show n - 1 - (j : ℕ) = n - ((j : ℕ) + 1) by omega]
    have h4 : (0 : ℝ) < (C.L : ℝ) ^ (n - ((j : ℕ) + 1)) := by positivity
    have h5 : (0 : ℝ) < (C.L : ℝ) ^ ((j : ℕ) + 1) := by positivity
    have h6 : (#(𝒮 j) : ℝ) * ((C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ (n - ((j : ℕ) + 1)))⁻¹ ^ 4) ≤ (K : ℝ) ^ 4 := by
      refine le_of_mul_le_mul_right ?_ (by positivity : 0 < ((C.L : ℝ) ^ (n - ((j : ℕ) + 1)) * (C.L : ℝ) ^ ((j : ℕ) + 1)) ^ 4)
      refine (le_of_eq ?_).trans (h2.trans_eq (by ring))
      field_simp
    calc _ = r ^ (n - ((j : ℕ) + 1)) * ((#(𝒮 j) : ℝ) * ((C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ (n - ((j : ℕ) + 1)))⁻¹ ^ 4)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
  refine (sum_le_sum fun j _ => hscale j).trans ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [Fin.sum_univ_eq_sum_range (fun j => r ^ (n - 1 - j)) n, sum_range_reflect (fun j => r ^ j) n, le_div_iff₀ (sub_pos.2 hr1), geom_sum_mul_neg]
  linarith only [pow_pos hr0 n]

/-- **The first family of regular terms in the layer `n` of the body of a component** (Core `lem:component-cost`, "The terms of the label"): beyond a block size there are `ᾱ > 0` and a function `B`
of the exponent such that for a component `X` of a label of the order `n`, a label `ℓ₁` of the order `n`, and a field `U` which is regular with the constant `ᾱ` for `ℓ₁`, the cell terms and the far
terms of `ℓ₁` at any cells of the layer `n` in the body of `X` are together at most `2B(β') (1 - L^{-β'})⁻¹ (500 M R_n)⁴`, and any terms of the scale `n` at base points in the body, with the action of
the coupling of this scale, are together at most `2B(β') (500 M R_n)⁴`. -/
theorem exists_norm_sum_lastLayer_le [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L) {h : ℕ} (hLh : L = 2 * h + 1) (hh : 1 ≤ h) :
    ∃ Mc m₀ : ℕ, ∀ {P₀ : DerivedConstants G.lieInput_of_compactSpace L}, P₀.Good → PairGridGood G G.lieInput_of_compactSpace G.isClosed_mats G.isConnected_carrier h hh P₀ →
    ∀ {βd : ℝ}, βd ≤ P₀.βb → ∀ (Br : ℝ) (mc eM : ℕ), Mc ≤ L ^ mc → m₀ ≤ eM →
    ∀ {α₀ α₁ κ E₀ : ℝ}, 0 < α₀ → 0 < α₁ → polarisationKappa ≤ κ → 0 < E₀ → ∀ K₉ : ℝ, ∃ (ᾱ : ℝ) (B : ℝ → ℝ), 0 < ᾱ ∧ (∀ β', 0 ≤ B β') ∧
      ∀ C : CubeSystem, C.L = L → C.eM = eM → ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.HasNumbers P₀ βd Br mc → ∀ {n : ℕ} (ℓ ℓ₁ : Label C n), ℓ₁.Formation → ℓ₁.Separated → (∀ i ≤ n, 24 ≤ C.R i) →
      ∀ {P : Type} (T : TermAction N C P) (D : DensityCouplings N C) {ℓr : ℝ}, 32 * (C.M : ℝ) * C.L ^ C.k ≤ ℓr → ℓr ≤ C.size →
        (∀ j : Fin n, (D.E (j + 1) (ℓ₁.succ_le_k j)).IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) (ℓ₁.succ_le_k j)).unionSites X) α₀ α₁ α₀) E₀ κ ∧
          c.IsCovariantFamily (ℓ₁.succ_le_k j) (D.E (j + 1) (ℓ₁.succ_le_k j)) ∧ ℓ₁.IsCutoff (j + 1) (ℓ₁.succ_le_k j) (T.cutoff (j + 1)) ∧
          c.IsRefCoeff K₉ ℓr (ℓ₁.succ_le_k j) (D.E (j + 1) (ℓ₁.succ_le_k j)) E₀ (D.β (j + 1))) →
      ∀ {Pr : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}, ℓ.IsSmallOld Pr X → ∀ {U : GField G C.size}, ℓ₁.IsRegularInside c.hG univ ᾱ U → ∀ β' ∈ Set.Ioc 0 βd,
      (∀ (𝒮 𝒮' : ∀ j : Fin n, Finset (C.pi (j + 1) (ℓ₁.succ_le_k j)).Idx) (𝒬 : ∀ j : Fin n, (C.pi (j + 1) (ℓ₁.succ_le_k j)).Idx → Finset (C.cells (j + 1) (ℓ₁.succ_le_k j)).Idx)
        (𝒯 : ∀ j : Fin n, (C.pi (j + 1) (ℓ₁.succ_le_k j)).Idx → (C.cells (j + 1) (ℓ₁.succ_le_k j)).Idx → Finset (Finset (C.pi (j + 1) (ℓ₁.succ_le_k j)).Idx)),
        (∀ j, ∀ b ∈ 𝒮 j, ℓ₁.cellLayer (ℓ₁.succ_le_k j) b = n ∧ (C.pi (j + 1) (ℓ₁.succ_le_k j)).sites b ⊆ ℓ.bodyDomain X 0) →
        (∀ j, ∀ b ∈ 𝒮' j, ℓ₁.cellLayer (ℓ₁.succ_le_k j) b = n ∧ (C.pi (j + 1) (ℓ₁.succ_le_k j)).sites b ⊆ ℓ.bodyDomain X 0) →
        (∀ j, ∀ b ∈ 𝒮' j, 𝒬 j b ⊆ (C.cells (j + 1) (ℓ₁.succ_le_k j)).pointsIn ((C.pi (j + 1) (ℓ₁.succ_le_k j)).sites b)) → (∀ j b z, 𝒯 j b z ⊆ ℓ₁.farDomains (ℓ₁.succ_le_k j) b z) →
        ‖∑ j, ∑ b ∈ 𝒮 j, T.cellTerm D ℓ₁ (C.spacing 0 : ℂ) c.hG (ℓ₁.succ_le_k j) b U.toConfig‖ +
          ‖∑ j, ∑ b ∈ 𝒮' j, ∑ z ∈ 𝒬 j b, ∑ X' ∈ 𝒯 j b z, (D.E (j + 1) (ℓ₁.succ_le_k j) X' (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG _ U.toConfig) z -
            D.E (j + 1) (ℓ₁.succ_le_k j) X' (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG _ 1) z)‖ ≤ 2 * B β' * (1 / (1 - (C.L : ℝ) ^ (-β')) * (500 * (C.M * C.R n)) ^ 4)) ∧
      ∀ j : Fin n, (j : ℕ) + 1 = n → ∀ (𝒱 𝒱' : Finset (C.cells (j + 1) (ℓ₁.succ_le_k j)).Idx) (𝒯 : (C.cells (j + 1) (ℓ₁.succ_le_k j)).Idx → Finset (Finset (C.pi (j + 1) (ℓ₁.succ_le_k j)).Idx)),
        (∀ z ∈ 𝒱, (C.cells (j + 1) (ℓ₁.succ_le_k j)).centre z ∈ ℓ.bodyDomain X 0) → (∀ z ∈ 𝒱', (C.cells (j + 1) (ℓ₁.succ_le_k j)).centre z ∈ ℓ.bodyDomain X 0) →
        (∀ z, 𝒯 z ⊆ ℓ₁.baseDomains (ℓ₁.succ_le_k j) z) →
        ‖∑ z ∈ 𝒱, ∑ X' ∈ 𝒯 z, (D.E (j + 1) (ℓ₁.succ_le_k j) X' (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG _ U.toConfig) z -
            D.E (j + 1) (ℓ₁.succ_le_k j) X' (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG _ 1) z)‖ +
          ‖∑ z ∈ 𝒱', (D.β (j + 1) : ℂ) * weightedAction (T.cutoff (j + 1) * (C.cells (j + 1) (ℓ₁.succ_le_k j)).hat z) U.toConfig‖ ≤ 2 * B β' * (500 * (C.M * C.R n)) ^ 4 := by
  classical
  obtain ⟨Mc, m₀, hterm⟩ := exists_norm_cellTerm_le hsimple hL hLh hh
  refine ⟨Mc, m₀, fun {P₀} hP₀ hpg {βd} hd Br mc eM hMc hm {α₀ α₁ κ E₀} hα₀ hα₁ hκ hE₀ K₉ => ?_⟩
  obtain ⟨ᾱ, B, hᾱ, hB, hterm⟩ := hterm hP₀ hpg hd Br mc eM hMc hm hα₀ hα₁ hκ hE₀ K₉
  refine ⟨ᾱ, B, hᾱ, hB, ?_⟩
  intro C hCL hCe c hK Pp hp n ℓ ℓ₁ hf hs hR P T D ℓr hℓr hℓs hfam Pr X hX U hU β' hβ'
  subst hCL
  have hbound := fun (j : Fin n) b => hterm C rfl hCe c hK Pp hp ℓ₁ hf hs hR (ℓ₁.succ_le_k j) j.2 T D (hfam j).1 (hfam j).2.1 (hfam j).2.2.1 hℓr hℓs (hfam j).2.2.2 hU b β' hβ'
  have hvol := hX.card_bodyDomain_le
  refine ⟨fun 𝒮 𝒮' 𝒬 𝒯 h𝒮 h𝒮' h𝒬 h𝒯 => ?_, fun j hjn 𝒱 𝒱' 𝒯 h𝒱 h𝒱' h𝒯 => ?_⟩
  · -- the cells of the layer `n`
    have hsum : ∀ 𝒞 : ∀ j : Fin n, Finset (C.pi (j + 1) (ℓ₁.succ_le_k j)).Idx, (∀ j, ∀ b ∈ 𝒞 j, (C.pi (j + 1) (ℓ₁.succ_le_k j)).sites b ⊆ ℓ.bodyDomain X 0) →
        ∑ j : Fin n, (#(𝒞 j) : ℝ) * (B β' * (C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ (n - ((j : ℕ) + 1)))⁻¹ ^ (4 + β')) ≤ B β' * (1 / (1 - (C.L : ℝ) ^ (-β')) * (500 * (C.M * C.R n)) ^ 4) := fun 𝒞 h𝒞 => by
      have h1 := mul_le_mul_of_nonneg_left (sum_cells_lastLayer_le ℓ.ord_le (by omega) hβ'.1 hvol h𝒞) (hB β')
      push_cast at h1
      refine (le_of_eq ?_).trans h1
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have h1 : ‖∑ j, ∑ b ∈ 𝒮 j, T.cellTerm D ℓ₁ (C.spacing 0 : ℂ) c.hG (ℓ₁.succ_le_k j) b U.toConfig‖ ≤ B β' * (1 / (1 - (C.L : ℝ) ^ (-β')) * (500 * (C.M * C.R n)) ^ 4) := by
      refine (norm_sum_le_of_le _ fun j _ => ?_).trans (hsum 𝒮 fun j b hb => (h𝒮 j b hb).2)
      rw [← nsmul_eq_mul]
      refine (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ fun b hb => ?_)
      have h2 := (hbound j b).1 fun _ _ y hy => absurd (mem_univ y) hy
      rwa [(h𝒮 j b hb).1] at h2
    have h2 : ‖∑ j, ∑ b ∈ 𝒮' j, ∑ z ∈ 𝒬 j b, ∑ X' ∈ 𝒯 j b z, (D.E (j + 1) (ℓ₁.succ_le_k j) X' (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG _ U.toConfig) z -
        D.E (j + 1) (ℓ₁.succ_le_k j) X' (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG _ 1) z)‖ ≤ B β' * (1 / (1 - (C.L : ℝ) ^ (-β')) * (500 * (C.M * C.R n)) ^ 4) := by
      refine (norm_sum_le_of_le _ fun j _ => ?_).trans (hsum 𝒮' fun j b hb => (h𝒮' j b hb).2)
      rw [← nsmul_eq_mul]
      refine (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ fun b hb => ?_)
      have hcard : (#(𝒬 j b) : ℝ) ≤ (C.M : ℝ) ^ 4 := by
        have h3 := card_le_card (h𝒬 j b hb)
        rw [← unionSites_singleton, card_pointsIn_unionSites (C.cells_side_dvd_pi _), card_singleton, one_mul, CubeSystem.pi_side, Scales.cells_side, Nat.mul_div_cancel _ (pow_pos C.L_pos _)] at h3
        exact_mod_cast h3
      have hnn : 0 ≤ B β' * ((C.L : ℝ) ^ (n - ((j : ℕ) + 1)))⁻¹ ^ (4 + β') := mul_nonneg (hB β') (by positivity)
      refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (B β' * ((C.L : ℝ) ^ (n - ((j : ℕ) + 1)))⁻¹ ^ (4 + β')) fun z _ => ?_).trans ?_)
      · have h3 := (hbound j b).2.1 z _ (h𝒯 j b z) fun _ _ _ _ y hy => absurd (mem_univ y) hy
        rwa [(h𝒮' j b hb).1] at h3
      · rw [nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hcard hnn).trans_eq (by ring)
    linarith only [h1, h2]
  · -- the scale `n`
    have hcard : ∀ 𝒞 : Finset (C.cells (j + 1) (ℓ₁.succ_le_k j)).Idx, (∀ z ∈ 𝒞, (C.cells (j + 1) (ℓ₁.succ_le_k j)).centre z ∈ ℓ.bodyDomain X 0) → (#𝒞 : ℝ) ≤ (500 * (C.M * C.R n)) ^ 4 := fun 𝒞 h𝒞 => by
      have hu : (C.cells (j + 1) (ℓ₁.succ_le_k j)).IsUnion (ℓ.bodyDomain X 0) := by
        have h1 : (C.pi n ℓ.ord_le).IsUnion (ℓ.bodyDomain X 0) := CubeGrid.isUnion_enlargeSites _ _ _
        exact h1.of_dvd ((C.cells_side_dvd_pi (ℓ₁.succ_le_k j)).trans (C.pi_side_dvd_pi_of_le hjn.le ℓ.ord_le))
      have h2 : #((C.cells (j + 1) (ℓ₁.succ_le_k j)).unionSites 𝒞) ≤ (500 * (C.M * C.R n) * C.L ^ n) ^ 4 := (card_le_card fun x hx => by
        have h3 := hu _ (h𝒞 _ (mem_unionSites.1 hx))
        rw [cubeOf_centre] at h3
        exact h3 (mem_sites_cubeOf x)).trans hvol
      have h4 : C.L ^ ((j : ℕ) + 1) = C.L ^ n := by rw [hjn]
      rw [card_unionSites, Scales.cells_side, h4, mul_pow _ (C.L ^ n)] at h2
      exact_mod_cast Nat.le_of_mul_le_mul_right h2 (pow_pos (pow_pos C.L_pos _) _)
    have hb0 : (C.pi (j + 1) (ℓ₁.succ_le_k j)).Idx := (C.pi (j + 1) (ℓ₁.succ_le_k j)).cubeOf 0
    have h1 : ‖∑ z ∈ 𝒱, ∑ X' ∈ 𝒯 z, (D.E (j + 1) (ℓ₁.succ_le_k j) X' (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG _ U.toConfig) z -
        D.E (j + 1) (ℓ₁.succ_le_k j) X' (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG _ 1) z)‖ ≤ (500 * (C.M * C.R n)) ^ 4 * B β' := by
      refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (B β') fun z _ => (hbound j hb0).2.2.1 z _ (h𝒯 z) fun _ _ _ _ y hy => absurd (mem_univ y) hy).trans ?_)
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcard 𝒱 h𝒱) (hB β')
    have h2 : ‖∑ z ∈ 𝒱', (D.β (j + 1) : ℂ) * weightedAction (T.cutoff (j + 1) * (C.cells (j + 1) (ℓ₁.succ_le_k j)).hat z) U.toConfig‖ ≤ (500 * (C.M * C.R n)) ^ 4 * B β' := by
      refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (B β') fun z _ => (hbound j hb0).2.2.2 z fun _ _ _ _ _ _ _ y hy => absurd (mem_univ y) hy).trans ?_)
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcard 𝒱' h𝒱') (hB β')
    linarith only [h1, h2]

end CoreLean.WilsonLoop

end
