module

public import CoreLean.WilsonLoop.Core.BlockGaugePaths
public import CoreLean.WilsonLoop.Core.FlowGaugeOutside
public import CoreLean.WilsonLoop.Core.FlowStepForms
public import CoreLean.WilsonLoop.Core.LayerChains
public import CoreLean.WilsonLoop.Core.MoveGaugeSecondOrder
public import CoreLean.WilsonLoop.Core.StepPointBounds

/-!
# The gauge of a move in the unit of a localised setting

At the centre `x` of a block of side `b(x)` in a unit `a(x)` the derivative `Λ_W K` of the transformation of a gauged
move is at most a constant times `(b(x)/a(x))²` times the unit norm of `K` near `x` (Core, `lem:collar-flow`, "Three
linear maps").  In the gauge of the unit cube about `x` the base is `e^{ia₀B}` with `b‖B‖ = O(b/a)`, and the form
`Ad_uK` changes over the block by `O(b/a²)`.

## Main statements

* `CoreLean.WilsonLoop.exists_norm_moveGaugeDeriv_le_sq`

## References

* Core `lem:collar-flow`, `eq:unit-gauge`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages PairConcrete RetainedGauge
  RetainedVariational WalkLocal Blocks SmallFieldBlocks Transports

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A change of a form along a bond in the gauge of a cube: if `V = e^{iY}` and `Ad_V P' - P = Δ` then
`‖P' - P‖ ≤ ‖Δ‖ + 4‖Y‖‖P‖`, for `V ∈ G` and `‖Y‖ ≤ 1/4`. -/
theorem norm_sub_le_of_Ad_sub {G : GaugeGroup N} [NeZero N] {V : (Mat)ˣ} (hV : V ∈ G.carrier) {Y P P' : Mat}
    (hY : V = expU (Complex.I • Y)) (hYn : ‖Y‖ ≤ 1 / 4) : ‖P' - P‖ ≤ ‖Ad V P' - P‖ + 4 * ‖Y‖ * ‖P‖ := by
  have h₁ : ‖(V : Mat) - 1‖ ≤ 2 * ‖Y‖ := by
    have h₂ : ‖Complex.I • Y‖ = ‖Y‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    rw [hY, expU_val, ← h₂]
    exact RetainedSmallField.norm_exp_sub_one_le_two (by rw [h₂]; linarith only [hYn])
  have h₂ : ‖Ad V P - P‖ ≤ 4 * ‖Y‖ * ‖P‖ := by
    have h₃ := norm_Ad_sub_le V P
    have h₄ : ‖((V⁻¹ : (Mat)ˣ) : Mat)‖ = 1 := CStarRing.norm_of_mem_unitary (G.unitary _ (G.carrier.inv_mem hV))
    rw [h₄, mul_one] at h₃
    have h₅ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg P)
    linarith only [h₃, h₅]
  have h₃ : ‖P' - P‖ = ‖Ad V P' - Ad V P‖ := by rw [← Ad_sub, SmallPlaquettes.norm_Ad_unitary G hV]
  rw [h₃]
  exact (norm_sub_le_norm_sub_add_norm_sub (Ad V P') P (Ad V P)).trans
    (add_le_add le_rfl (by rw [norm_sub_rev]; exact h₂))

/-- **The bound of `Λ_W` of the second order** (Core, `lem:collar-flow`, "Three linear maps").  There are `c₀ > 0` and
`C` which depend on `G` and `L` only, such that for a reference field `U` with a constant `t ≤ c₀`, for
`W = e^{ia₀A}U` with `a(x)‖A‖ ≤ c₀` on the block of its centre `x ∈ Y'`, and for a form `K` whose unit norm with the
unit `a(x)` is at most `m` on this block, `‖(Λ_W K)(x)‖ ≤ C (b(x)/a(x))² m`. -/
theorem exists_norm_moveGaugeDeriv_le_sq [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier] {L : ℕ} (hL : 3 ≤ L) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
      {R R' : ℕ} [NeZero R'] (𝔖 : LocalisedSetting he R he' R'), S.L = L →
      2 * S.L ≤ R' * S.L ^ e' → 𝔖.D'.HasCollar 𝔖.Y → ∀ {e₁ : ℕ} (he₁ : e₁ ≤ e') {t : ℝ}, 0 ≤ t →
      t ≤ c₀ → ∀ {hG : G.LieInput} {U : SupportField G 𝔖.X}, IsReferenceField 𝔖 hG t U →
      ∀ {A K : Form1 N S.size}, ∀ x ∈ 𝔖.Y, bc 𝔖.D'.toDomSeq x = x → ∀ {m : ℝ}, 0 ≤ m →
      (∀ z, 2 * dinf z x < S.L ^ 𝔖.D'.toDomSeq.sc x → (∀ μ, 𝔖.D.spacingAt x * ‖A μ z‖ ≤ c₀) ∧
        unitNorm (U.extend 1).toConfig K (𝔖.D.spacingAt x) z ≤ m) →
      ‖moveGaugeDeriv (𝔖.D'.reblock e₁ he₁).toSeqDom
          ((𝔖.cutConfig (U.extend 1).toConfig A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
          (K.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) (x.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)‖ ≤
        C * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ 2 * m := by
  obtain ⟨ρ, C, hρ, hC, hnear⟩ := exists_norm_moveGaugeDeriv_le_near_const (N := N) G ((L - 1) / 2) (by omega)
  refine ⟨min (1 / 256) (ρ / 4), C * 12, by positivity, by positivity, ?_⟩
  intro S e e' he he' R R' _ 𝔖 hSL hRM hcol e₁ he₁ t ht htc hG U hU A K x hx hbc m hm hAK
  obtain rfl := hSL
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = min (1 / 256) (ρ / 4) := ⟨_, rfl⟩
  rw [← hc₀] at htc hAK
  have hc₁ : c₀ ≤ 1 / 256 := hc₀ ▸ min_le_left _ _
  have hc₂ : 4 * c₀ ≤ ρ := by
    have h₁ : c₀ ≤ ρ / 4 := hc₀ ▸ min_le_right _ _
    linarith only [h₁]
  have hc₃ : 0 ≤ c₀ := ht.trans htc
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : Lattices.SeqDom, S₁ = (𝔖.D'.reblock e₁ he₁).toSeqDom := ⟨_, rfl⟩
  have hn := (𝔖.D'.reblock e₁ he₁).size_eq_N0
  have hRM₁ : 2 * S.L ≤ (R' * S.L ^ (e' - e₁)) * S.L ^ e₁ :=
    hRM.trans_eq (DomainSeq.reblock_mul_pow S he₁ R').symm
  have hh : SequenceAverages.hS (𝔖.D'.reblock e₁ he₁).toSeqDom = (S.L - 1) / 2 := by
    have h : S.L = 2 * SequenceAverages.hS (𝔖.D'.reblock e₁ he₁).toSeqDom + 1 :=
      SequenceAverages.L_eq (𝔖.D'.reblock e₁ he₁).toSeqDom
    omega
  -- the block of `x`
  obtain ⟨j, hj⟩ : ∃ j, j = 𝔖.D'.toDomSeq.sc x := ⟨_, rfl⟩
  have hjk : j ≤ S.k := hj ▸ 𝔖.D'.toDomSeq.sc_le x
  obtain ⟨p, hp⟩ : ∃ p : BPt (𝔖.D'.reblock e₁ he₁).toSeqDom,
    p = determiningBlockOfFine (𝔖.D'.reblock e₁ he₁).toSeqDom (x.cast hn) := ⟨_, rfl⟩
  have hxp : (𝔖.D'.reblock e₁ he₁).toSeqDom.ef (x.cast hn) ∈ (𝔖.D'.reblock e₁ he₁).toSeqDom.Δy p.val := by
    rw [hp]; exact mem_determiningBlockOfFine _ _
  have hpj : p.val.1 = j := by
    rw [hj]; exact ((𝔖.D'.reblock e₁ he₁).sc_eq_and_mem_sites_of_ef_mem_Δy p hxp).1.symm
  have hcentre : (S.cells j hjk).centre ((S.cells j hjk).cubeOf x) = x := by
    subst hj
    exact (𝔖.D'.bc_toDomSeq_eq_centre_cubeOf x).symm.trans hbc
  have hnearp {z : Site S.size} (hz : (𝔖.D'.reblock e₁ he₁).toSeqDom.ef (z.cast hn) ∈
      (𝔖.D'.reblock e₁ he₁).toSeqDom.Δy p.val) : 2 * dinf z x < S.L ^ j := by
    have h₁ := ((𝔖.D'.reblock e₁ he₁).ef_mem_Δy_iff_cubeOf_eq p z).1 hz
    have h₂ := ((𝔖.D'.reblock e₁ he₁).ef_mem_Δy_iff_cubeOf_eq p x).1 hxp
    have h₃ : (S.cells j hjk).cubeOf z = (S.cells j hjk).cubeOf x := by
      subst hpj; exact h₁.trans h₂.symm
    have h₄ := DomainSeq.two_mul_dinf_centre_cubeOf_lt hjk z
    rwa [h₃, hcentre] at h₄
  have hcube {z : Site S.size} (hz : 2 * dinf z x < S.L ^ j) :
      (S.cells j hjk).cubeOf z = (S.cells j hjk).cubeOf x := by
    refine Cubes.near_zero.1 (CubeGrid.near_cubeOf_iff_dinf_centre_le.2 ?_)
    rw [hcentre, mul_zero, add_zero, Scales.cells_side]
    omega
  have hxe : (𝔖.D'.reblock e₁ he₁).toSeqDom.ef (x.cast hn) = p.val.2 := by
    have h₂ := ((𝔖.D'.reblock e₁ he₁).ef_mem_Δy_iff_cubeOf_eq p x).1 hxp
    have h₃ := (𝔖.D'.reblock e₁ he₁).emb_centre_bptSite p
    rw [← h₂] at h₃
    have h₄ : (S.cells p.val.1 p.2.1).centre ((S.cells p.val.1 p.2.1).cubeOf x) = x := by
      subst hpj; exact hcentre
    have h₅ : S.emb ((S.cells p.val.1 p.2.1).centre ((S.cells p.val.1 p.2.1).cubeOf x)) = p.val.2 := h₃
    rw [h₄] at h₅
    rw [(𝔖.D'.reblock e₁ he₁).ef_eq_emb, Site.cast_symm_cast]
    exact h₅
  -- the units
  obtain ⟨a, ha⟩ : ∃ a, a = 𝔖.D.spacingAt x := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 𝔖.D'.spacingAt x := ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = S.spacing 0 := ⟨_, rfl⟩
  have hap : 0 < a := ha ▸ 𝔖.D.spacingAt_pos x
  have hbp : 0 < b := hb ▸ 𝔖.D'.spacingAt_pos x
  have ha₀p : 0 < a₀ := ha₀ ▸ S.spacing_pos 0
  have hba : b ≤ a := by rw [ha, hb]; exact 𝔖.spacingAt_le x
  have hbj : b = (S.L : ℝ) ^ j * a₀ := by
    rw [hb, ha₀, hj]; exact S.spacing_eq_pow_mul _
  have ha₀b : a₀ ≤ b := by
    rw [hbj]; exact le_mul_of_one_le_left ha₀p.le (one_le_pow₀ (by exact_mod_cast S.L_pos))
  have hspx : Lattices.sp (𝔖.D'.reblock e₁ he₁).toSeqDom.L (𝔖.D'.reblock e₁ he₁).toSeqDom.k p.val.1 = b := by
    rw [hpj, hb, hj]; exact S.sp_eq_spacing (𝔖.D'.toDomSeq.sc x)
  have haC : PairConcrete.aC (𝔖.D'.reblock e₁ he₁).toSeqDom = (a₀ : ℂ) := by
    rw [ha₀]; exact LocalisedSetting.aC_eq (𝔖 := 𝔖) rfl
  rw [← hj, ← ha] at hAK
  rw [← ha, ← hb]
  -- a block of one site
  rcases Nat.eq_zero_or_pos j with h0 | h1
  · have h₁ : moveGaugeDeriv (𝔖.D'.reblock e₁ he₁).toSeqDom
        ((𝔖.cutConfig (U.extend 1).toConfig A).cast hn) (K.cast hn) (x.cast hn) = 0 := by
      refine LocalisedSetting.moveGaugeDeriv_eq_zero _ _ fun h₂ ↦ ?_
      have h₄ : (x.cast hn).cast hn.symm ∈ 𝔖.D'.Ω 1 := (𝔖.D'.reblock e₁ he₁).ef_mem_toSeqDom_Ω.1 h₂
      rw [Site.cast_symm_cast] at h₄
      have h₃ : 1 ≤ 𝔖.D'.toDomSeq.sc x := (𝔖.D'.toDomSeq.mem_iff x 1).1 (𝔖.D'.mem_toDomSeq_Ω.2 h₄)
      omega
    rw [h₁, norm_zero]
    positivity
  -- the sites of the block lie in `Y'` and in the unit cube
  have hY {z : Site S.size} (hz : 2 * dinf z x < S.L ^ j) : z ∈ 𝔖.Y := by
    have hxΩ : x ∈ 𝔖.D'.Ω j := 𝔖.D'.mem_toDomSeq_Ω.1 ((𝔖.D'.toDomSeq.mem_iff x _).2 hj.le)
    exact hcol.Ω_one_subset (𝔖.D'.Ω_anti h1
      (𝔖.D'.isUnion_cells hjk x hxΩ (CubeGrid.mem_sites.2 (hcube hz))))
  have hjsc : S.L ^ j ≤ S.L ^ 𝔖.D.toDomSeq.sc x :=
    Nat.pow_le_pow_right S.L_pos (by rw [hj]; exact 𝔖.sc_le x)
  obtain ⟨u, Au, r₀, r₁, r₂, hr, hAu, -, -⟩ := hU.unitGauge x hx
  have hr₀ : (r₀ : ℝ) ≤ c₀ := by
    have h₁ := NNReal.coe_nonneg r₁
    have h₂ := NNReal.coe_nonneg r₂
    linarith only [hr, htc, h₁, h₂]
  have hdu (z : Site S.size) (μ : Fin 4) : dinf (z + unit S.size μ) x ≤ dinf z x + 1 := by
    have h₁ := dinf_triangle (z + unit S.size μ) z x
    have h₂ := dinf_add_unit z μ
    omega
  have hQ {z : Site S.size} (hz : 2 * dinf z x < S.L ^ j) (μ : Fin 4) : (μ, z) ∈ bondsIn (𝔖.D.unitCube x) := by
    have h₁ := hdu z μ
    have h₂ : 0 < S.L ^ j := pow_pos S.L_pos j
    have h₃ : dinf z x ≤ 2 * S.L ^ 𝔖.D.toDomSeq.sc x := by omega
    have h₄ : dinf (z + unit S.size μ) x ≤ 2 * S.L ^ 𝔖.D.toDomSeq.sc x := by omega
    exact mem_bondsIn.2 ⟨(DomainSeq.mem_unitCube 𝔖.D).2 h₃, (DomainSeq.mem_unitCube 𝔖.D).2 h₄⟩
  have hAu' {z : Site S.size} (hz : 2 * dinf z x < S.L ^ j) (μ : Fin 4) :
      (U.extend 1).toConfig.gauge (fun z ↦ (u z : (Mat)ˣ)) μ z = expU ((Complex.I * (a₀ : ℂ)) • Au μ z) ∧
        a * ‖Au μ z‖ ≤ c₀ := by
    have h₁ := hAu (μ, z) (hQ hz μ)
    rw [← ha, ← ha₀] at h₁
    exact ⟨h₁.2.1, h₁.2.2.trans hr₀⟩
  -- the forms in the gauge of the cube
  obtain ⟨A', hA'⟩ : ∃ A' : Form1 N S.size, A' = AdF1 (fun z ↦ (u z : (Mat)ˣ)) A := ⟨_, rfl⟩
  have hA'n (μ : Fin 4) (z : Site S.size) : ‖A' μ z‖ = ‖A μ z‖ := by
    rw [hA']; exact SmallPlaquettes.norm_Ad_unitary G (u z).2 (A μ z)
  obtain ⟨B, hB⟩ : ∃ B : Form1 N S.size, B = movedForm (S.spacing 0) A' Au := ⟨_, rfl⟩
  have hsm {Y : Mat} (hY : a * ‖Y‖ ≤ c₀) : a₀ * ‖Y‖ ≤ 1 / 256 :=
    ((mul_le_mul_of_nonneg_right (ha₀b.trans hba) (norm_nonneg Y)).trans hY).trans hc₁
  have hBn {z : Site S.size} (hz : 2 * dinf z x < S.L ^ j) (μ : Fin 4) : a * ‖B μ z‖ ≤ 4 * c₀ := by
    rw [hB]
    refine (mul_norm_movedForm_le (S := S) (ha₀ ▸ ha₀b.trans hba) (η := c₀) (η' := c₀)
      (by rw [hA'n]; exact (hAK z hz).1 μ) (hAu' hz μ).2 hc₁ hc₁).trans_eq (by ring)
  have hBe {z : Site S.size} (hz : 2 * dinf z x < S.L ^ j) (μ : Fin 4)
      (hz' : 2 * dinf (z + unit S.size μ) x < S.L ^ j) :
      (𝔖.cutConfig (U.extend 1).toConfig A).gauge (fun z ↦ (u z : (Mat)ˣ)) μ z =
        expU (Complex.I • (a₀ : ℂ) • B μ z) := by
    have h₁ := 𝔖.cutConfig_eq_expMul (U.extend 1).toConfig A (μ, z) (mem_bondsIn.2 ⟨hY hz, hY hz'⟩)
    have h₂ := expU_movedForm (S := S) (A := A') (A' := Au) (μ := μ) (x := z)
      (by rw [← ha₀, hA'n]; linarith only [hsm ((hAK z hz).1 μ)])
      (by rw [← ha₀]; linarith only [hsm (hAu' hz μ).2])
    have h₃ : 𝔖.cutConfig (U.extend 1).toConfig A μ z =
        expU ((Complex.I * (S.spacing 0 : ℂ)) • A μ z) * (U.extend 1).toConfig μ z := h₁
    rw [smul_smul, hB, ha₀, h₂, ← ha₀, ← (hAu' hz μ).1, Config.gauge, Config.gauge, h₃, ← ha₀, hA', AdF1, ← Ad_smul,
      RelativeAverage.expU_Ad]
    group
  -- the oscillation of the form in the gauge of the cube
  have hKn {z : Site S.size} (hz : 2 * dinf z x < S.L ^ j) (μ : Fin 4) : a * ‖K μ z‖ ≤ m :=
    (mul_norm_le_unitNorm hap.le μ).trans (hAK z hz).2
  have hDK {z : Site S.size} (hz : 2 * dinf z x < S.L ^ j) (μ ν : Fin 4) :
      ‖Ad ((U.extend 1).toConfig ν z) (K μ (z + unit S.size ν)) - K μ z‖ ≤ a₀ * (m / a ^ 2) := by
    have h₁ := mul_le_mul_of_nonneg_left
      (norm_le_pi_norm (fun i ↦ gradU (S.spacing 0 : ℂ) (U.extend 1).toConfig K i z) (ν, μ)) (sq_nonneg a)
    have h₂ : 0 ≤ a * ‖fun κ ↦ K κ z‖ := by positivity
    have h₃ := (hAK z hz).2
    unfold unitNorm at h₃
    have h₄ : gradU (S.spacing 0 : ℂ) (U.extend 1).toConfig K (ν, μ) z =
      (a₀ : ℂ)⁻¹ • (Ad ((U.extend 1).toConfig ν z) (K μ (z + unit S.size ν)) - K μ z) := by rw [ha₀]; rfl
    have h₅ : a ^ 2 * ‖gradU (S.spacing 0 : ℂ) (U.extend 1).toConfig K (ν, μ) z‖ ≤ m := by
      linarith only [h₁, h₂, h₃]
    rw [h₄, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha₀p.le, ← mul_assoc,
      mul_comm (a ^ 2), mul_assoc, inv_mul_le_iff₀ ha₀p] at h₅
    rw [← mul_div_assoc, le_div_iff₀' (by positivity)]
    exact h₅
  have hosc {z : Site S.size} (hz : 2 * dinf z x < S.L ^ j) (μ : Fin 4) :
      ‖Ad (u z : (Mat)ˣ) (K μ z) - Ad (u x : (Mat)ˣ) (K μ x)‖ ≤ (2 * S.L ^ j : ℕ) * (2 * (a₀ * (m / a ^ 2))) := by
    have h₁ := norm_le_of_bondPathIn (G := G) (V := (RelativeAverage.oneC : Config N S.size))
      (fun _ _ ↦ G.carrier.one_mem) (f := fun w ↦ Ad (u w : (Mat)ˣ) (K μ w) - Ad (u x : (Mat)ˣ) (K μ x))
      (P := fun w ↦ dinf w x ≤ dinf z x) (m := 2 * S.L ^ j) (x := x) (z := z) (D := 2 * (a₀ * (m / a ^ 2)))
      (fun w hw _ ν ↦ ?_) ((bondPathIn_dinf x z).mono (fun _ h ↦ h) ?_) (sub_self _)
    · exact h₁
    · have hw' : 2 * dinf w x < S.L ^ j := by omega
      have h₂ := norm_sub_le_of_Ad_sub (G := G)
        (V := (U.extend 1).toConfig.gauge (fun z ↦ (u z : (Mat)ˣ)) ν w)
        (G.carrier.mul_mem (G.carrier.mul_mem (u w).2 ((U.extend 1).isGField_toConfig ν w))
          (G.carrier.inv_mem (u (w + unit S.size ν)).2))
        (Y := (a₀ : ℂ) • Au ν w) (P := Ad (u w : (Mat)ˣ) (K μ w))
        (P' := Ad (u (w + unit S.size ν) : (Mat)ˣ) (K μ (w + unit S.size ν)))
        (by rw [smul_smul]; exact (hAu' hw' ν).1)
        (by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha₀p.le]
          linarith only [hsm (hAu' hw' ν).2])
      have h₃ : Ad ((U.extend 1).toConfig.gauge (fun z ↦ (u z : (Mat)ˣ)) ν w)
          (Ad (u (w + unit S.size ν) : (Mat)ˣ) (K μ (w + unit S.size ν))) - Ad (u w : (Mat)ˣ) (K μ w) =
            Ad (u w : (Mat)ˣ) (Ad ((U.extend 1).toConfig ν w) (K μ (w + unit S.size ν)) - K μ w) := by
        rw [Ad_sub, ← Ad_mul, ← Ad_mul, Config.gauge, inv_mul_cancel_right]
      rw [h₃, SmallPlaquettes.norm_Ad_unitary G (u w).2, SmallPlaquettes.norm_Ad_unitary G (u w).2, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg ha₀p.le] at h₂
      have h₄ : 4 * (a₀ * ‖Au ν w‖) * ‖K μ w‖ ≤ a₀ * (m / a ^ 2) := by
        have h₅ : ‖Au ν w‖ ≤ 1 / 256 / a := by
          rw [le_div_iff₀' hap]; exact (hAu' hw' ν).2.trans hc₁
        have h₆ : ‖K μ w‖ ≤ m / a := by rw [le_div_iff₀' hap]; exact hKn hw' μ
        have h₇ := mul_le_mul h₅ h₆ (norm_nonneg _) (by positivity)
        have h₈ := mul_le_mul_of_nonneg_left h₇ (by positivity : 0 ≤ 4 * a₀)
        have h₉ : 4 * a₀ * (1 / 256 / a * (m / a)) = 1 / 64 * (a₀ * (m / a ^ 2)) := by field_simp; ring
        have h₁₀ : 0 ≤ a₀ * (m / a ^ 2) := by positivity
        linarith only [h₈, h₉, h₁₀]
      change ‖Ad 1 (Ad (u (w + unit S.size ν) : (Mat)ˣ) (K μ (w + unit S.size ν)) - Ad (u x : (Mat)ˣ) (K μ x)) -
        (Ad (u w : (Mat)ˣ) (K μ w) - Ad (u x : (Mat)ˣ) (K μ x))‖ ≤ _
      rw [Ad_one, sub_sub_sub_cancel_right]
      linarith only [h₂, h₄, hDK hw' μ ν]
    · have h₂ := d1_le_four_dinf x z
      rw [dinf_comm x z] at h₂
      omega
  -- the bound
  have h₁ := hnear (𝔖.D'.reblock e₁ he₁).toSeqDom hh hRM₁ p
    (W := (𝔖.cutConfig (U.extend 1).toConfig A).cast hn) (u := fun z ↦ (u (z.cast hn.symm) : (Mat)ˣ))
    (B := B.cast hn) (K := K.cast hn) (X := fun μ ↦ Ad (u x : (Mat)ˣ) (K μ x))
    (β := b / a * (4 * c₀)) (ω := 4 * (b / a) ^ 2 * m) (m := b / a * m) (fun z ↦ (u _).2) (fun μ z hz hz' ↦ ?_)
    (by positivity) ?_ (by positivity) (by positivity) (fun μ ↦ ?_) (x.cast hn) hxe
  · refine h₁.trans ?_
    have h₂ : b / a * (4 * c₀) * (b / a * m) ≤ (b / a) ^ 2 * m := by
      have h₃ := mul_le_mul_of_nonneg_right (by linarith only [hc₁] : 4 * c₀ ≤ 1)
        (by positivity : 0 ≤ (b / a) ^ 2 * m)
      calc b / a * (4 * c₀) * (b / a * m) = 4 * c₀ * ((b / a) ^ 2 * m) := by ring
        _ ≤ 1 * ((b / a) ^ 2 * m) := h₃
        _ = (b / a) ^ 2 * m := one_mul _
    have h₃ := mul_le_mul_of_nonneg_left h₂ hC.le
    have h₄ : 0 ≤ C * ((b / a) ^ 2 * m) := by positivity
    linarith only [h₃, h₄]
  · obtain ⟨y, rfl⟩ : ∃ y : Site S.size, y.cast hn = z := ⟨z.cast hn.symm, Site.cast_cast_symm hn z⟩
    rw [← Site.cast_add_unit] at hz'
    have hy := hnearp hz
    have hy' := hnearp hz'
    rw [hspx, haC]
    refine ⟨?_, ?_, ?_⟩
    · have h₂ := hBe hy μ hy'
      rw [Form1.cast_apply_cast, ← h₂, Config.gauge, Config.gauge, Config.cast_apply_cast, ← Site.cast_add_unit,
        Site.cast_symm_cast, Site.cast_symm_cast]
    · rw [Form1.cast_apply_cast]
      calc b * ‖B μ y‖ = b / a * (a * ‖B μ y‖) := by field_simp
        _ ≤ b / a * (4 * c₀) := mul_le_mul_of_nonneg_left (hBn hy μ) (by positivity)
    · rw [Form1.cast_apply_cast, Site.cast_symm_cast]
      refine (mul_le_mul_of_nonneg_left (hosc hy μ) hbp.le).trans_eq ?_
      push_cast
      have h₂ : (S.L : ℝ) ^ j * a₀ = b := hbj.symm
      calc b * (2 * (S.L : ℝ) ^ j * (2 * (a₀ * (m / a ^ 2)))) = 4 * b * ((S.L : ℝ) ^ j * a₀) * (m / a ^ 2) := by ring
        _ = 4 * (b / a) ^ 2 * m := by rw [h₂]; field_simp
  · refine le_trans ?_ hc₂
    exact mul_le_of_le_one_left (by positivity) ((div_le_one hap).2 hba)
  · rw [hspx, SmallPlaquettes.norm_Ad_unitary G (u x).2]
    have h₂ : 2 * dinf x x < S.L ^ j := by
      rw [dinf_self, mul_zero]; exact pow_pos S.L_pos j
    calc b * ‖K μ x‖ = b / a * (a * ‖K μ x‖) := by field_simp
      _ ≤ b / a * m := mul_le_mul_of_nonneg_left (hKn h₂ μ) (by positivity)

end CoreLean.WilsonLoop

end

end
