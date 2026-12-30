module

public import CoreLean.WilsonLoop.Core.CellLayerSum
public import CoreLean.WilsonLoop.Core.LowerScaleDomains
public import CoreLean.WilsonLoop.Proof.CellTermBound

/-!
# The first family of regular terms in the body of a component

Core (`BALABAN_CORE.tex`), the proof of `prop:lumped-real`, "The terms attached to `Z`": the cell terms and the far terms of the scales `j < n` whose sets lie in the body of a component `X` are
read at a configuration which is regular inside the body.  By `exists_norm_cellTerm_le` each of them has the bound of `eq:theorem-two`, and the sum over the cells (`CoreTerm.sum_cells_le`) is at most
the number `𝖤_n(X)` of `def:relative-factor` and a multiple of `(M R_n)⁴`, which bounds the number of the points of the layer `n` in the body (`exists_norm_sum_cellTerm_le`).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices RetainedSmallField Cubes CubeGrid _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n j : ℕ} {ℓ : Label C n} {hj : j ≤ C.k} {P : Type*}

/-- **The cells outside `Ω_j` have no terms of the scale `j`**: the regular terms and the coupling of this scale live on `Λ_j`. -/
theorem TermAction.cellTerm_eq_zero (T : TermAction N C P) (D : DensityCouplings N C) (hf : ℓ.Formation) (hR : ∀ i ≤ n, 24 ≤ C.R i) (hjn : j ≤ n) (hφ : ℓ.IsCutoff j hj (T.cutoff j)) {a : ℂ}
    (hG : G.LieInput) {b : (C.pi j hj).Idx} (hb : ℓ.cellLayer hj b < j) (U : Config N C.size) : T.cellTerm D ℓ a hG hj b U = 0 := by
  have hnot : ∀ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites b), (C.cells j hj).centre z ∉ ℓ.Ω j := fun z hz h => by
    have h1 := ℓ.isUnion_Ω j hjn _ h
    rw [mem_sites.1 (mem_pointsIn.1 hz)] at h1
    exact Label.centre_notMem_Ω hb (h1 (centre_mem_sites b))
  refine sum_eq_zero fun z hz => ?_
  have h1 : (C.cells j hj).centre z ∉ ℓ.innerΛ j hj := fun h => hnot z hz (ℓ.Λ_subset_Ω j (shrinkSites_subset _ _ h))
  have h2 : T.cutoff j * (C.cells j hj).hat z = 0 := funext fun x => by
    by_contra h
    have h3 : x ∈ ℓ.Λ j := by_contra fun hx => left_ne_zero_of_mul h (hφ.eq_zero x hx)
    have h4 := (dinf_lt_of_hat_ne_zero (right_ne_zero_of_mul h)).le
    rw [Scales.cells_side] at h4
    have h5 : C.L ^ j ≤ C.M * C.L ^ j := Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
    exact hnot z hz (hf.mem_Ω_of_dinf_le hR hjn h3 (by omega))
  rw [ite_eq_right h1, h2]
  simp [weightedAction, plaquetteAction]

/-- **The first family of regular terms in the body of a component** (Core `prop:lumped-real`, "The terms attached to `Z`"): beyond a block size there are `ᾱ > 0` and a function `B` of the exponent
such that for a component `X` of a term of the order `n` and a field `U` which is regular inside the body of `X` with the constant `ᾱ`, the cell terms of any sets `𝒮 j` of cells of the scales
`j < n` with sets in the body, and the far terms of any sets `𝒯 j` of domains with sets in the body, are together at most `𝖤_n(X)`, with `E₁ ≥ 2B(β')`, and
`2B(β') (1 - L^{-β'})⁻¹ (500 M R_n)⁴`. -/
theorem exists_norm_sum_cellTerm_le [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L) {h : ℕ} (hLh : L = 2 * h + 1) (hh : 1 ≤ h) :
    ∃ Mc m₀ : ℕ, ∀ {P₀ : DerivedConstants G.lieInput_of_compactSpace L}, P₀.Good → PairGridGood G G.lieInput_of_compactSpace G.isClosed_mats G.isConnected_carrier h hh P₀ →
    ∀ {βd : ℝ}, βd ≤ P₀.βb → ∀ (Br : ℝ) (mc eM : ℕ), Mc ≤ L ^ mc → m₀ ≤ eM →
    ∀ {α₀ α₁ κ E₀ : ℝ}, 0 < α₀ → 0 < α₁ → polarisationKappa ≤ κ → 0 < E₀ → ∀ K₉ : ℝ, ∃ (ᾱ : ℝ) (B : ℝ → ℝ), 0 < ᾱ ∧ (∀ β', 0 ≤ B β') ∧
      ∀ C : CubeSystem, C.L = L → C.eM = eM → ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG → (∀ l, 0 ≤ c.Ec l + c.ϱ l) →
      ∀ Pp : PairSpaceParams N C G, Pp.HasNumbers P₀ βd Br mc → ∀ {n : ℕ} (t : CoreTerm C G n), t.label.Formation → t.label.Separated → (∀ i ≤ n, 24 ≤ C.R i) →
      ∀ (T : TermAction N C P) (D : DensityCouplings N C) {ℓr : ℝ}, 32 * (C.M : ℝ) * C.L ^ C.k ≤ ℓr → ℓr ≤ C.size →
        (∀ j : Fin n, (j : ℕ) + 1 < n →
          (D.E (j + 1) (t.label.succ_le_k j)).IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites X) α₀ α₁ α₀) E₀ κ ∧
          c.IsCovariantFamily (t.label.succ_le_k j) (D.E (j + 1) (t.label.succ_le_k j)) ∧ t.label.IsCutoff (j + 1) (t.label.succ_le_k j) (T.cutoff (j + 1)) ∧
          c.IsRefCoeff K₉ ℓr (t.label.succ_le_k j) (D.E (j + 1) (t.label.succ_le_k j)) E₀ (D.β (j + 1))) →
      ∀ {Pr : OperationParams} {X : Finset (C.pi n t.label.ord_le).Idx}, t.label.IsSmallOld Pr X → ∀ {U : GField G C.size}, t.label.IsRegularInside c.hG (t.label.bodyDomain X 0) ᾱ U →
      ∀ β' ∈ Set.Ioc 0 βd, ∀ {E₁ : ℝ} (ĝ : ℕ → ℝ), 2 * B β' ≤ E₁ →
      ∀ (𝒮 : ∀ j : Fin n, Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx) (𝒯 : ∀ j : Fin n, Finset (Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx)),
        (∀ j, ∀ b ∈ 𝒮 j, (j : ℕ) + 1 < n ∧ (C.pi n t.label.ord_le).unionSites (t.label.cellDomain (t.label.succ_le_k j) b) ⊆ t.label.bodyDomain X 0) →
        (∀ j, ∀ X' ∈ 𝒯 j, ∃ hjn : (j : ℕ) + 1 < n, (C.pi n t.label.ord_le).unionSites (C.scaleDomain hjn t.label.ord_le X') ⊆ t.label.bodyDomain X 0) →
        ‖∑ j, ∑ b ∈ 𝒮 j, T.cellTerm D t.label (C.spacing 0 : ℂ) c.hG (t.label.succ_le_k j) b U.toConfig‖ +
          ‖∑ j : Fin n, ∑ b, ∑ z ∈ (C.cells (j + 1) (t.label.succ_le_k j)).pointsIn (t.label.innerΛ (j + 1) (t.label.succ_le_k j)) with
              (C.cells (j + 1) (t.label.succ_le_k j)).centre z ∈ (C.pi (j + 1) (t.label.succ_le_k j)).sites b, ∑ X' ∈ t.label.farDomains (t.label.succ_le_k j) b z with X' ∈ 𝒯 j,
                (D.E (j + 1) (t.label.succ_le_k j) X' (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG _ U.toConfig) z -
                  D.E (j + 1) (t.label.succ_le_k j) X' (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG _ 1) z)‖ ≤
          t.cellCost c ((C.pi n t.label.ord_le).unionSites X) E₁ β' ĝ + 2 * B β' * (1 / (1 - (C.L : ℝ) ^ (-β')) * (500 * (C.M * C.R n)) ^ 4) := by
  classical
  obtain ⟨Mc, m₀, hterm⟩ := exists_norm_cellTerm_le (P := P) hsimple hL hLh hh
  refine ⟨Mc, m₀, fun {P₀} hP₀ hpg {βd} hd Br mc eM hMc hm {α₀ α₁ κ E₀} hα₀ hα₁ hκ hE₀ K₉ => ?_⟩
  obtain ⟨ᾱ, B, hᾱ, hB, hterm⟩ := hterm hP₀ hpg hd Br mc eM hMc hm hα₀ hα₁ hκ hE₀ K₉
  refine ⟨ᾱ, B, hᾱ, hB, ?_⟩
  intro C hCL hCe c hK hEc Pp hp n t hf hs hR T D ℓr hℓr hℓs hfam Pr X hX U hU β' hβ' E₁ ĝ hE₁ 𝒮 𝒯 h𝒮 h𝒯
  subst hCL
  have hL1 : (1 : ℝ) < C.L := by exact_mod_cast (by omega : 1 < C.L)
  have hq : 0 < 1 / (1 - (C.L : ℝ) ^ (-β')) := one_div_pos.2 (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hL1 (neg_lt_zero.2 hβ'.1)))
  -- the number of the points of the layers in the body
  obtain ⟨S, hS⟩ : ∃ S, S = 1 / (1 - (C.L : ℝ) ^ (-β')) * ∑ i : Fin n, (t.layerCount (i + 1) (t.label.succ_le_k i) (t.label.bodyDomain X 0) : ℝ) := ⟨_, rfl⟩
  have hsum : ∀ 𝒬 : ∀ j : Fin n, Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx,
      (∀ j, ∀ b ∈ 𝒬 j, (j : ℕ) + 1 ≤ t.label.cellLayer (t.label.succ_le_k j) b ∧ (C.pi (j + 1) (t.label.succ_le_k j)).sites b ⊆ t.label.bodyDomain X 0) →
      ∑ j, ∑ b ∈ 𝒬 j, B β' * (C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ (t.label.cellLayer (t.label.succ_le_k j) b - (j + 1)))⁻¹ ^ (4 + β') ≤ B β' * S := fun 𝒬 h𝒬 => by
    have h1 := t.sum_cells_le (by omega) hβ'.1 (𝒮 := 𝒬) (fun j b hb => (h𝒬 j b hb).1) (Y := t.label.bodyDomain X 0) fun j b hb => (h𝒬 j b hb).2
    rw [← hS] at h1
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left h1 (hB β'))
    simp only [mul_sum, mul_assoc]
  -- the cell terms
  have hcells : ‖∑ j, ∑ b ∈ 𝒮 j, T.cellTerm D t.label (C.spacing 0 : ℂ) c.hG (t.label.succ_le_k j) b U.toConfig‖ ≤ B β' * S := by
    refine le_trans ?_ (hsum (fun j => (𝒮 j).filter fun b => (j : ℕ) + 1 ≤ t.label.cellLayer (t.label.succ_le_k j) b) fun j b hb => ⟨(mem_filter.1 hb).2, ?_⟩)
    · refine norm_sum_le_of_le _ fun j _ => ?_
      rw [sum_filter]
      refine norm_sum_le_of_le _ fun b hb => ?_
      obtain ⟨hjn, hbY⟩ := h𝒮 j b hb
      obtain ⟨hE, hcov, hφ, href⟩ := hfam j hjn
      split_ifs with hlay
      · refine (hterm C rfl hCe c hK Pp hp t.label hf hs hR (t.label.succ_le_k j) hjn.le T D hE hcov hφ hℓr hℓs href hU b β' hβ').1 fun x hx y hy => ?_
        have h1 := distGE_unionSites_enlargeIter (g := C.pi n t.label.ord_le) ((C.pi n t.label.ord_le).ballCubes ((C.pi (j + 1) (t.label.succ_le_k j)).centre b)
          ((t.label.cellReach (t.label.succ_le_k j) b + 2) * (C.pi (j + 1) (t.label.succ_le_k j)).side)) 0 1 x (siteBox_subset_unionSites_ballCubes hx) y (mem_compl.2 fun h => hy (hbY h))
        rw [one_mul, CubeSystem.pi_side] at h1
        have h2 : 2 * (C.M * C.L ^ ((j : ℕ) + 1)) ≤ C.M * C.L ^ n := by
          have h3 : C.L ^ ((j : ℕ) + 1) * C.L ≤ C.L ^ n := (pow_succ _ _).symm.trans_le (Nat.pow_le_pow_right C.L_pos hjn)
          have h4 := Nat.mul_le_mul_left (C.L ^ ((j : ℕ) + 1)) (by omega : 2 ≤ C.L)
          have h5 := Nat.mul_le_mul_left C.M (h4.trans h3)
          exact (by ring : 2 * (C.M * C.L ^ ((j : ℕ) + 1)) = C.M * (C.L ^ ((j : ℕ) + 1) * 2)).trans_le h5
        omega
      · rw [T.cellTerm_eq_zero D hf hR hjn.le hφ c.hG (not_le.1 hlay), norm_zero]
    · exact (sites_subset_siteBox b).trans ((siteBox_mono _ (by
        have := Nat.le_mul_of_pos_left (C.pi (j + 1) (t.label.succ_le_k j)).side (by omega : 0 < t.label.cellReach (t.label.succ_le_k j) b + 2)
        omega)).trans ((Label.lowerCellCube_subset_unionSites_cellDomain (ℓ := t.label)).trans (h𝒮 j b (mem_filter.1 hb).1).2))
  -- the far terms
  have hfar : ‖∑ j : Fin n, ∑ b, ∑ z ∈ (C.cells (j + 1) (t.label.succ_le_k j)).pointsIn (t.label.innerΛ (j + 1) (t.label.succ_le_k j)) with
      (C.cells (j + 1) (t.label.succ_le_k j)).centre z ∈ (C.pi (j + 1) (t.label.succ_le_k j)).sites b, ∑ X' ∈ t.label.farDomains (t.label.succ_le_k j) b z with X' ∈ 𝒯 j,
        (D.E (j + 1) (t.label.succ_le_k j) X' (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG _ U.toConfig) z -
          D.E (j + 1) (t.label.succ_le_k j) X' (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG _ 1) z)‖ ≤ B β' * S := by
    refine le_trans ?_ (hsum (fun j => univ.filter fun b => (j : ℕ) + 1 ≤ t.label.cellLayer (t.label.succ_le_k j) b ∧
      (C.pi (j + 1) (t.label.succ_le_k j)).sites b ⊆ t.label.bodyDomain X 0) fun j b hb => (mem_filter.1 hb).2)
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [sum_filter]
    refine norm_sum_le_of_le _ fun b _ => ?_
    -- a base point with a domain of the set
    have hpt : ∀ z, (C.cells (j + 1) (t.label.succ_le_k j)).centre z ∈ t.label.innerΛ (j + 1) (t.label.succ_le_k j) →
        (C.cells (j + 1) (t.label.succ_le_k j)).centre z ∈ (C.pi (j + 1) (t.label.succ_le_k j)).sites b → ∀ X' ∈ t.label.farDomains (t.label.succ_le_k j) b z, X' ∈ 𝒯 j →
        (j : ℕ) + 1 ≤ t.label.cellLayer (t.label.succ_le_k j) b ∧ (C.pi (j + 1) (t.label.succ_le_k j)).sites b ⊆ t.label.bodyDomain X 0 := fun z hz hzb X' hX' hX'𝒯 => by
      obtain ⟨hjn, hXY⟩ := h𝒯 j X' hX'𝒯
      refine ⟨not_lt.1 fun hlt => ?_, fun x hx => hXY (CubeSystem.unionSites_enlargeIter_three_subset_scaleDomain hjn t.label.ord_le X' (unionSites_mono (subset_enlargeIter 3 X') ?_))⟩
      · have h1 := t.label.isUnion_Ω (j + 1) hjn.le _ (t.label.Λ_subset_Ω _ (shrinkSites_subset _ _ hz))
        rw [mem_sites.1 hzb] at h1
        exact Label.centre_notMem_Ω hlt (h1 (centre_mem_sites b))
      · have h1 := mem_unionSites.1 (mem_pointsIn.1 (mem_filter.1 (mem_filter.1 hX').1).2.1)
        rw [mem_sites.1 hzb] at h1
        exact mem_unionSites.2 ((mem_sites.1 hx).symm ▸ h1)
    split_ifs with hb
    · have hcard : #((C.cells (j + 1) (t.label.succ_le_k j)).pointsIn ((C.pi (j + 1) (t.label.succ_le_k j)).sites b)) = C.M ^ 4 := by
        rw [← unionSites_singleton, card_pointsIn_unionSites (C.cells_side_dvd_pi _), card_singleton, one_mul, CubeSystem.pi_side, Scales.cells_side, Nat.mul_div_cancel _ (pow_pos C.L_pos _)]
      have hnn : 0 ≤ B β' * ((C.L : ℝ) ^ (t.label.cellLayer (t.label.succ_le_k j) b - (j + 1)))⁻¹ ^ (4 + β') := mul_nonneg (hB β') (by positivity)
      refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (B β' * ((C.L : ℝ) ^ (t.label.cellLayer (t.label.succ_le_k j) b - (j + 1)))⁻¹ ^ (4 + β')) fun z _ => ?_).trans ?_)
      · by_cases hjn : (j : ℕ) + 1 < n
        · obtain ⟨hE, hcov, hφ, href⟩ := hfam j hjn
          refine (hterm C rfl hCe c hK Pp hp t.label hf hs hR (t.label.succ_le_k j) hjn.le T D hE hcov hφ hℓr hℓs href hU b β' hβ').2.1 z _ (filter_subset _ _) fun X' hX' x hx y hy => ?_
          obtain ⟨hjn', hXY⟩ := h𝒯 j X' (mem_filter.1 hX').2
          have h1 := distGE_unionSites_enlargeIter (g := C.pi (j + 1) (t.label.succ_le_k j)) X' 0 3 x hx y
            (mem_compl.2 fun h => hy (hXY (CubeSystem.unionSites_enlargeIter_three_subset_scaleDomain hjn' t.label.ord_le X' h)))
          rw [CubeSystem.pi_side] at h1
          omega
        · rw [filter_eq_empty_iff.2 fun X' _ hX' => hjn (h𝒯 j X' hX').1, sum_empty, norm_zero]
          exact hnn
      · rw [nsmul_eq_mul]
        have h1 : (#((C.cells (j + 1) (t.label.succ_le_k j)).pointsIn (t.label.innerΛ (j + 1) (t.label.succ_le_k j)) |>.filter fun z =>
            (C.cells (j + 1) (t.label.succ_le_k j)).centre z ∈ (C.pi (j + 1) (t.label.succ_le_k j)).sites b) : ℝ) ≤ (C.M : ℝ) ^ 4 := by
          exact_mod_cast (card_le_card fun z hz => mem_pointsIn.2 (mem_filter.1 hz).2).trans hcard.le
        exact (mul_le_mul_of_nonneg_right h1 hnn).trans_eq (by ring)
    · refine (norm_eq_zero.2 (sum_eq_zero fun z hz => sum_eq_zero fun X' hX' => ?_)).le
      obtain ⟨h1, h2⟩ := mem_filter.1 hz
      exact absurd (hpt z (mem_pointsIn.1 h1) h2 X' (mem_filter.1 hX').1 (mem_filter.1 hX').2) hb
  -- the layers below `n` are those of the component
  have hcount : ∑ i : Fin n, (t.layerCount (i + 1) (t.label.succ_le_k i) (t.label.bodyDomain X 0) : ℝ) ≤
      ∑ i : Fin n, (t.layerCount (i + 1) (t.label.succ_le_k i) ((C.pi n t.label.ord_le).unionSites X) : ℝ) + (500 * (C.M * C.R n)) ^ 4 := by
    have h1 : ∀ i : Fin n, (t.layerCount (i + 1) (t.label.succ_le_k i) (t.label.bodyDomain X 0) : ℝ) ≤
        (t.layerCount (i + 1) (t.label.succ_le_k i) ((C.pi n t.label.ord_le).unionSites X) : ℝ) + if (i : ℕ) + 1 = n then (500 * ((C.M : ℝ) * C.R n)) ^ 4 else 0 := fun i => by
      split_ifs with hi
      · have h2 : ∀ (m : ℕ) (hm : m ≤ C.k), m = n → t.layerCount m hm (t.label.bodyDomain X 0) ≤ (500 * (C.M * C.R n)) ^ 4 := by
          rintro _ _ rfl
          exact t.layerCount_bodyDomain_last_le hX
        exact le_add_of_nonneg_of_le (Nat.cast_nonneg _) (by exact_mod_cast h2 _ (t.label.succ_le_k i) hi)
      · rw [add_zero]
        exact Nat.cast_le.2 (t.layerCount_bodyDomain_le hX (by omega : (i : ℕ) + 1 < n))
    refine (sum_le_sum fun i _ => h1 i).trans ?_
    rw [sum_add_distrib]
    refine add_le_add_right ?_ _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [univ_eq_empty, sum_empty]
      positivity
    · refine (sum_eq_single (⟨n - 1, by omega⟩ : Fin n) (fun i _ hi => ite_eq_right fun h => hi (Fin.ext (show (i : ℕ) = n - 1 by omega))) fun h => (h (mem_univ _)).elim).trans_le ?_
      exact (ite_eq_left (show n - 1 + 1 = n by omega)).le
  have hcost : B β' * S + B β' * S ≤ 2 * B β' * (1 / (1 - (C.L : ℝ) ^ (-β')) * ∑ i : Fin n, (t.layerCount (i + 1) (t.label.succ_le_k i) ((C.pi n t.label.ord_le).unionSites X) : ℝ)) +
      2 * B β' * (1 / (1 - (C.L : ℝ) ^ (-β')) * (500 * (C.M * C.R n)) ^ 4) := by
    rw [hS, ← two_mul, ← mul_assoc, ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcount hq.le) (mul_nonneg zero_le_two (hB β'))
  refine (add_le_add hcells hfar).trans (hcost.trans (add_le_add_left ?_ _))
  have hE₁0 : 0 ≤ E₁ := (mul_nonneg zero_le_two (hB β')).trans hE₁
  unfold CoreTerm.cellCost
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg hE₁0 (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _))
  refine mul_le_mul hE₁ ?_ (mul_nonneg hq.le (sum_nonneg fun _ _ => Nat.cast_nonneg _)) hE₁0
  rw [mul_sum]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sum_nonneg fun l _ => mul_nonneg (by positivity) (hEc l))) (Nat.cast_nonneg _)

end CoreLean.WilsonLoop

end
