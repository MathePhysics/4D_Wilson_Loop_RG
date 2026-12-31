module

public import CoreLean.WilsonLoop.Core.CurrentLocality
public import CoreLean.WilsonLoop.Core.ExplicitConditionsBridge
public import CoreLean.WilsonLoop.Core.ProductForm
public import CoreLean.WilsonLoop.Core.ExplicitChangeField
public import CoreLean.WilsonLoop.Core.ExplicitExcess
public import CoreLean.WilsonLoop.Core.HolderNeighbour
public import CoreLean.WilsonLoop.Core.MinimiserRoots
public import CoreLean.WilsonLoop.Core.PairSpaceGauge

/-!
# Outer bounds at the real third configuration

Core `eq:chain-entry` and `eq:entry-bounds`. For a pointwise bound on the
current the divergence costs one inverse fine spacing. We retain the
Hölder gain at that spacing. For a plaquette the change of field uses
only first differences.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa Lattices SeqDom SequenceAverages
  SequenceOperators RetainedSmallField PairConcrete RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

omit [NeZero N] in
/-- At the real member of the family of `prop:chain-excess` the reference
current in `eq:chain-entry` is that of the base. The estimate retains the
factor from the first difference in `D* K`. -/
theorem thirdCentreCurrent {S : Scales} {e R : ℕ} {he : e ≤ S.mT}
    {D : DomainSeq S e he R} {X : Finset (Site S.size)}
    {U Ub W₀ U₁ : Config N S.size} {H : Form1 N S.size} {F : SecondEntryForms N S.size}
    {w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {β : ℝ} {p : Site S.size → ℝ}
    (h : F.IsFormOf G (S.spacing 0 : ℂ) U X fun b ↦
      current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) H Ub) b.1.1 b.1.2 -
        current (S.spacing 0 : ℂ) hG W₀ b.1.1 b.1.2)
    (hψ : F.ψ = 0)
    (hs : ∀ x ∈ X, F.IsOfSizeOn U X {x} (D.toDomSeq.sc x) β (p x))
    (hc : EqOnBondsIn X U₁ ((expMul (S.spacing 0 : ℂ) H Ub).gauge w))
    (hw : ∀ x ∈ X, w x ∈ G.carrier) {μ : Fin 4} {x : Site S.size}
    (hb : (μ,x) ∈ innerBondsIn X) :
    let l := D.toDomSeq.sc x
    let a := S.spacing l
    a ^ 3 * ‖current (S.spacing 0 : ℂ) hG U₁ μ x‖ ≤
      a ^ 3 * ‖current (S.spacing 0 : ℂ) hG W₀ μ x‖ +
        (1 + 3 * (a / S.spacing 0) * (1 / (S.L : ℝ) ^ l) ^ β) * p x := by
  classical
  intro l a
  have ha : 0 < a := S.spacing_pos _
  have h₀ := S.spacing_pos 0
  have hx := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn _ hb)).1
  have ht : x ∈ ({x} : Finset (Site S.size)) := Finset.mem_singleton_self _
  have hp := (hs x hx).p_le _ hb ht
  have hn : 2 < S.size := by linarith only [S.four_mul_pow_lt_size (Nat.zero_le S.k), pow_zero S.L]
  let q := (1 / (S.L : ℝ) ^ l) ^ β
  have hdiff (ν : Fin 4) (hν : ν ≠ μ) :
      ‖Dbw (S.spacing 0 : ℂ) U ν (F.K ν μ) x‖ ≤ (S.spacing 0)⁻¹ * (p x / a ^ 2 * q) := by
    let b : Bond S.size := ⟨x, ν, false⟩
    have h1 := d1_site_plus hn b
    obtain ⟨h₁,h₂⟩ := mem_innerBondsIn.1 hb ν hν
    have hK := (hs x hx).K_holder (ν,μ) b.site b.plus [b] ht
      (h₂ (mem_plaqCorners_self _ _ _)) ⟨⟨rfl, trivial⟩, rfl, by simp [h1]⟩
      (by rw [h1]; exact Nat.zero_lt_one) (by rw [h1]; exact Nat.one_le_pow _ _ S.L_pos)
      (fun _ hz ↦ ofs_mem_of_mem_boxHull_plaqCell hn hν h₁ h₂ hz)
    rw [Config.hol, List.map_singleton, List.prod_singleton, h1, Nat.cast_one,
      Nat.cast_pow] at hK
    rw [Dbw, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h₀.le]
    exact mul_le_mul_of_nonneg_left hK (inv_nonneg.2 h₀.le)
  have hD : a ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) U F.K μ x‖ ≤ 3 * (a / S.spacing 0) * q * p x := by
    simp only [Ds2, ← Finset.sum_filter, Finset.filter_ne']
    refine (mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun ν hν ↦
      hdiff ν (Finset.ne_of_mem_erase hν)) (pow_pos ha 3).le).trans_eq ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  let V := expMul (S.spacing 0 : ℂ) H Ub
  let g := fun y ↦ if y ∈ X then w y else 1
  have hg (y) : g y ∈ G.carrier := by
    by_cases hy : y ∈ X
    · simpa only [g, ite_eq_left hy] using hw y hy
    · simp [g, hy]
  have he : EqOnBondsIn X U₁ (V.gauge g) := by
    intro b hb'
    obtain ⟨h₁,h₂⟩ := mem_bondsIn.1 hb'
    rw [hc b hb']
    simp only [Config.gauge, V, g, ite_eq_left h₁, ite_eq_left h₂]
  have hJ : ‖current (S.spacing 0 : ℂ) hG U₁ μ x‖ = ‖current (S.spacing 0 : ℂ) hG V μ x‖ := by
    rw [current_congr_of_eqOnBondsIn _ hG he (b := (μ,x)) hb,
      current_gauge_of_mem_carrier _ hG V hg]
    exact G.opNorm_Ad (hg x) _
  have e := h.eq (μ,x) hb
  change current (S.spacing 0 : ℂ) hG V μ x - current (S.spacing 0 : ℂ) hG W₀ μ x =
    Ds2 (S.spacing 0 : ℂ) U F.K μ x + D0 (S.spacing 0 : ℂ) U F.ψ μ x + F.p μ x at e
  rw [hψ, show D0 (S.spacing 0 : ℂ) U 0 μ x = 0 by simp [D0, Dfw, Ad], add_zero] at e
  rw [hJ, sub_eq_iff_eq_add.mp e]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_pos ha 3).le).trans ?_
  rw [mul_add]
  have hsum := mul_le_mul_of_nonneg_left (norm_add_le (Ds2 (S.spacing 0 : ℂ) U F.K μ x)
    (F.p μ x)) (pow_pos ha 3).le
  rw [mul_add] at hsum
  change a ^ 3 * ‖F.p μ x‖ ≤ p x at hp
  exact (add_le_add_left (hsum.trans (add_le_add hD hp)) _).trans_eq (by unfold q; ring)

variable {C : CubeSystem} {e R R₀ : ℕ} {he : e ≤ C.mT} [NeZero R₀]
  {D : DomainSeq C.toScales e he R} {X : Finset (Site C.size)}
  {Ω : ℕ → Finset (Site C.size)} {n j : ℕ} {ρ : StepRadii}
  {p q t : Site C.size → ℝ} {β : ℝ}

/-- Numerical conditions for the outer regularity estimate. Here `q`
bounds the product at zero, `p` the excess and `t` the cost of the base
current in the common unit, zero when the base is the field itself. -/
structure ThirdCentreOuterNumbers (D : DomainSeq C.toScales e he R)
    (N n j : ℕ) (ρ : StepRadii) (β : ℝ) (X : Finset (Site C.size))
    (Ω : ℕ → Finset (Site C.size)) (p q t : Site C.size → ℝ) : Prop where
  /-- Growth of the regularity radii in `eq:layer-factor-plus`. -/
  growth : RadiusGrowth ρ.reg
  /-- Smallness for `cor:moved-plaquette`. -/
  small : ∀ i ≤ j, Real.sqrt N * (ρ.factor .strict n i * ρ.reg i) ≤ 1 / 512
  /-- Comparison of units in `prop:membership-chain`. -/
  layer : ∀ i ≤ j, ∀ x ∈ X ∩ Ω i, i ≤ D.toDomSeq.sc x
  /-- The allowance of `eq:excess-hypothesis` for the four sides of a plaquette. -/
  plaq : ∀ i ≤ j, ∀ x ∈ X ∩ Ω i, ∀ y ∈ X, dinf y x ≤ 1 →
    C.spacing i / D.spacingAt y * q y ≤ 1 / 512 ∧
    10 * (C.spacing i / D.spacingAt y * q y) ≤
      layerMargin ρ.β ρ.θ * 2⁻¹ ^ (n - i) * ρ.reg i
  /-- The allowance for the pointwise current, including the fine difference
  in `eq:chain-entry` with the modulus of `eq:entry-bounds`. -/
  current : ∀ i ≤ j, ∀ x ∈ X ∩ Ω i,
    (C.spacing i / D.spacingAt x) ^ 3 *
      (t x + (1 + 3 * (D.spacingAt x / C.spacing 0) *
        (1 / (C.L : ℝ) ^ D.toDomSeq.sc x) ^ β) * p x) ≤
          layerMargin ρ.β ρ.θ * 2⁻¹ ^ (n - i) * ρ.reg i

/-- The outer bounds in the units of the reading sequence, for
`lem:third-gauge-regular` with the real centre as field. The two comparisons
are the product at zero and the current formula of `prop:chain-excess`. -/
theorem thirdCentreOuterIn (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₀)
    {U U₁ W₀ Ub : Config N C.size} {H Δ : Form1 N C.size} {F : SecondEntryForms N C.size}
    {w g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hv : ρ.IsValid N C.L) (hL : 28 ≤ C.L) (hj : j ≤ n)
    (hn : ThirdCentreOuterNumbers D N n j ρ β X Ω p q t)
    (hU : IsGField G U)
    (hr : IsRegularIn hG D₀.toSeqDom (fun i ↦ ρ.factor .strict n i * ρ.reg i) n
      (fun i ↦ C.toTorus (Ω i)) (C.toTorus X) (U.cast D₀.size_eq_N0))
    (hg : ∀ x, g x ∈ G.carrier)
    (hm : EqOnBondsIn X (U₁.gauge g⁻¹) (expMul (C.spacing 0 : ℂ) H U))
    (hH : ∀ x ∈ X, unitNorm U H (D.spacingAt x) x ≤ q x)
    (hexc : F.IsFormOf G (C.spacing 0 : ℂ) U X fun b ↦
      current (C.spacing 0 : ℂ) hG (expMul (C.spacing 0 : ℂ) Δ Ub) b.1.1 b.1.2 -
        current (C.spacing 0 : ℂ) hG W₀ b.1.1 b.1.2)
    (hψ : F.ψ = 0)
    (hs : ∀ x ∈ X, F.IsOfSizeOn U X {x} (D.toDomSeq.sc x) β (p x))
    (hc : EqOnBondsIn X U₁ ((expMul (C.spacing 0 : ℂ) Δ Ub).gauge w))
    (hw : ∀ x ∈ X, w x ∈ G.carrier)
    (hbase : (W₀ = U ∧ ∀ x ∈ X, 0 ≤ t x) ∨
      ∀ x ∈ X, D.spacingAt x ^ 3 * ‖fun μ ↦ current (C.spacing 0 : ℂ) hG W₀ μ x‖ ≤ t x) :
    IsRegularIn hG D₀.toSeqDom (fun i ↦ ρ.factor (if j < n then .strict else .large) j i *
      ρ.reg i) j (fun i ↦ C.toTorus (Ω i)) (C.toTorus X) (U₁.cast D₀.size_eq_N0) := by
  let room := fun i ↦ layerMargin ρ.β ρ.θ * 2⁻¹ ^ (n - i) * ρ.reg i
  have pay (i) (hi : i ≤ j) :
      ρ.factor .strict n i * ρ.reg i + room i ≤
        ρ.factor (if j < n then .strict else .large) j i * ρ.reg i := by
    have h := layerFactor_mul_add_le (S := D₀.toSeqDom) (m := i) (t := room i) hL
      (by linarith only [hv.half_le] : 0 ≤ ρ.θ) hv.lt_one.le hv.β_nonneg hv.β_le
      hi hj le_rfl hv.reg_nonneg hn.growth (fun _ ↦ le_rfl) (fun h ↦ absurd h (lt_irrefl _))
    rw [div_self (Lattices.sp_pos D₀.toSeqDom.Lpos i).ne', one_mul] at h
    split_ifs at h ⊢ with hlt
    · exact h
    · obtain rfl := le_antisymm hj (le_of_not_gt hlt)
      exact h
  have hX := D₀.ef_preimage_toTorus X
  constructor
  · intro i hi μ ν x hne hx hp
    obtain ⟨x,rfl⟩ := Site.cast_surjective D₀.size_eq_N0 x
    have hold := hr.plaq i (hi.trans hj) μ ν _ hne hx hp
    rw [plaq_cast, D₀.a0_toSeqDom, D₀.sp_toSeqDom] at hold ⊢
    have hcorn := (plaqIn_fineSet_cast_iff hX).1 hp
    obtain ⟨hxX,hμ,hν,-⟩ := plaqCorners_subset_iff.1 hcorn
    have hxΩ := Finset.mem_inter.2 ⟨hxX, D₀.ef_cast_mem_toTorus_iff.1 hx⟩
    let b := min (1 / 512) (room i / 10)
    have ha := C.spacing_pos i
    have hq (y) (hy : y ∈ X) (hd : dinf y x ≤ 1) :
        C.spacing i / D.spacingAt y * q y ≤ b := by
      obtain ⟨h₁,h₂⟩ := hn.plaq i hi x hxΩ y hy hd
      exact le_min h₁ ((le_div_iff₀' (by norm_num : (0:ℝ) < 10)).2 h₂)
    have side (y) (hy : y ∈ X) (hd : dinf y x ≤ 1) (κ : Fin 4) :
        C.spacing i * ‖H κ y‖ ≤ b := by
      have hy' := D.spacingAt_pos y
      have hv' := (mul_norm_le_unitNorm hy'.le κ).trans (hH y hy)
      refine le_trans ?_ (hq y hy hd)
      apply le_trans _ (mul_le_mul_of_nonneg_left hv' (div_nonneg ha.le hy'.le))
      rw [← mul_assoc, div_mul_cancel₀ _ hy'.ne']
    have hx0 : dinf x x ≤ 1 := by simp
    have hb := (mul_nonneg ha.le (norm_nonneg _)).trans (side x hxX hx0 μ)
    have grad (κ κ' : Fin 4) : C.spacing i ^ 2 *
        ‖gradU (C.spacing 0 : ℂ) U H (κ,κ') x‖ ≤ 2 * b := by
      have ht := D.spacingAt_pos x
      have hi' : C.spacing i ≤ D.spacingAt x := C.spacing_monotone (hn.layer i hi x hxΩ)
      have h := (sq_mul_norm_gradU_le_unitNorm ht.le (κ,κ')).trans (hH x hxX)
      refine le_trans ?_ ((hq x hxX hx0).trans (le_mul_of_one_le_left hb (by norm_num)))
      apply le_trans _ (mul_le_mul_of_nonneg_left h (div_nonneg ha.le ht.le))
      rw [sq, sq, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ ht.ne']
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi' ha.le) (norm_nonneg _)
    have had (κ : Fin 4) (Z : Matrix (Fin N) (Fin N) ℂ) : ‖Ad (U κ x) Z‖ ≤ 2 * ‖Z‖ := by
      rw [G.opNorm_Ad (hU κ x)]
      exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
    have hα := nonneg_of_mul_nonneg_left ((hs_nonneg _).trans hold)
      (pow_pos (div_pos (C.spacing_pos 0) ha) 2)
    have hmoved := MovedPlaquette.moved_plaquette_cfg (NeZero.pos N) U H μ ν x (C.spacing_pos 0)
      (C.spacing_monotone (Nat.zero_le i)) hα hb (had μ) (had ν) hold
      (side x hxX hx0 μ) (side _ hμ (dinf_add_unit x μ) ν) (side _ hν (dinf_add_unit x ν) μ)
      (side x hxX hx0 ν) (grad μ ν) (grad ν μ) (hn.small i hi) (min_le_left _ _)
    have hg' : g⁻¹ x ∈ G.carrier := inv_mem (hg x)
    rw [← hs_plaq_gauge_sub_one (u := g⁻¹) hg', plaq_congr_of_bondsIn hm hcorn, expMul_ofReal]
    have hsum := hs_add_le
      ((plaq (MovedPlaquette.move U H (C.spacing 0)) μ ν x : Matrix (Fin N) (Fin N) ℂ) -
        (plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ))
      ((plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1)
    rw [sub_add_sub_cancel] at hsum
    refine (hsum.trans (add_le_add (hmoved.1.trans hmoved.2) hold)).trans ?_
    rw [add_comm, ← add_mul]
    exact mul_le_mul_of_nonneg_right
      ((add_le_add_right ((le_div_iff₀' (by norm_num : (0:ℝ) < 10)).1
        (show b ≤ room i / 10 from min_le_right _ _)) _).trans (pay i hi)) (sq_nonneg _)
  · intro i hi μ x hx hb
    obtain ⟨x,rfl⟩ := Site.cast_surjective D₀.size_eq_N0 x
    have hold := hr.current i (hi.trans hj) μ _ hx hb
    rw [D₀.aC_toSeqDom, current_cast, D₀.sp_toSeqDom] at hold ⊢
    have hb' := (isInteriorBond_fineSet_cast_iff hX).1 hb
    have hxX := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb')).1
    have hxΩ := Finset.mem_inter.2 ⟨hxX, D₀.ef_cast_mem_toTorus_iff.1 hx⟩
    have h := thirdCentreCurrent (D := D) hexc hψ hs hc hw hb'
    let J := fun V ↦ ‖current (C.spacing 0 : ℂ) hG V μ x‖
    let a := D.spacingAt x
    let δ := (1 + 3 * (a / C.spacing 0) * (1 / (C.L : ℝ) ^ D.toDomSeq.sc x) ^ β) * p x
    have ha : 0 < a := D.spacingAt_pos x
    have hW : a ^ 3 * J W₀ ≤ a ^ 3 * J U + t x := by
      rcases hbase with ⟨rfl,ht⟩ | hW
      · exact le_add_of_nonneg_right (ht x hxX)
      · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (pow_pos ha 3).le (norm_nonneg _)))
        exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm
          (fun ν ↦ current (C.spacing 0 : ℂ) hG W₀ ν x) μ) (pow_pos ha 3).le).trans (hW x hxX)
    have hJ : a ^ 3 * J U₁ ≤ a ^ 3 * J U + (t x + δ) := by
      rw [← add_assoc]
      exact h.trans (add_le_add_left hW _)
    have cancel (z : ℝ) : (C.spacing i / a) ^ 3 * (a ^ 3 * z) = C.spacing i ^ 3 * z := by
      rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ ha.ne']
    have h' := mul_le_mul_of_nonneg_left hJ
      (pow_pos (div_pos (C.spacing_pos i) ha) 3).le
    rw [mul_add, cancel, cancel] at h'
    exact (h'.trans (add_le_add hold (hn.current i hi x hxΩ))).trans (pay i hi)

end CoreLean.WilsonLoop
