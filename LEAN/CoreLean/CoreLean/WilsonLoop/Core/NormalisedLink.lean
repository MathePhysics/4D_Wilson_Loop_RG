module

public import CoreLean.WilsonLoop.Core.PlainOperationLink
public import CoreLean.WilsonLoop.Core.ComplexMinimiserAverages
public import CoreLean.WilsonLoop.Core.RetainedSupportTrivial
public import CoreLean.WilsonLoop.Core.CurrentTwoForms
public import CoreLean.WilsonLoop.Core.BoundaryTransport

/-!
# Boundary data and the normalisation of a link

Core, `lem:chain-link`, `eq:link-move` and `lem:argument-gauge`.
The averages of the two minimisers determine the action of the
end factors on a bond, even when the factors themselves are unknown.
A pure gauge separates the axial and relative normalisations at
the ends of each boundary bond in the support.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open Lattices SeqDom SequenceAverages SequenceIndex RetainedSmallField RetainedVariational
  RetainedGauge RetainedGaugedBound RetainedAxialRepresentative RetainedInteriorParentChain
  MultiscaleAverages BlockPaths LatticePaths AxialReference PairConcrete AverageHolo
  SmallFieldBlocks Blocks CubeGrid LatticeKappa

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput}
/-- The action of the end factors on a layer bond, from `eq:link`
and the prescribed averages of the two minimisers. -/
theorem exists_linkData_factor (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
    ∀ {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R] [NeZero R']
      {𝔖 : LocalisedSetting he R he' R'}, 2 * S.L ≤ R' * S.L ^ e' → 𝔖.D'.HasCollar 𝔖.Y →
    ∀ {ν : FlowNumbers} {n : ℕ} {Y₀ : Finset (Site S.size)} {ϑcol ϑf ϑ Cl Cfl cg τ₀ s t : ℝ}
      {Cβ : ℝ → ℝ} {U : SupportField G 𝔖.X} {Z Z' : MinimiserCentre G S}
      {χ : Site S.size → ℝ} {J : LinkArgument N S} {A y : Form1 N S.size}
      {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) S}
      {υ g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
    0 ≤ ν.a₀v → ν.a₀v ≤ c → 0 ≤ Z.bound → Z.radius ≤ c → Z.bound * Z.radius ≤ c →
    0 ≤ Z'.bound → Z'.radius ≤ c → Z'.bound * Z'.radius ≤ c →
    𝔖.IsLinkCentre hr hG ν ϑf U (fun _ ↦ 1) Z' → s ≤ ϑ →
    𝔖.IsChainLink n Y₀ hr hG ν ϑcol ϑf ϑ Cl U Z χ τ₀ s J A E υ →
    𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t τ₀ ⟨J.toFlowBase, A, E⟩ y g →
    ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, S.bondCells hi b ⊆ 𝔖.Y →
      𝔖.linkData n Y₀ J i b.1 b.2 =
        υ ((S.cells i hi).centre b.2) * FlowArgument.data ⟨J.toFlowBase, A, E⟩ i b.1 b.2 *
          (υ ((S.cells i hi).centre (b.2 + unit _ b.1)))⁻¹ := by
  obtain ⟨c, hc, hav⟩ := DomainSeq.exists_complexAverages_minimiserAt_eq hr hG L
  refine ⟨c, hc, ?_⟩
  intro S hL hm e e' R R' he he' _ _ 𝔖 hR hY ν n Y₀ ϑcol ϑf ϑ Cl Cfl cg τ₀ s t Cβ U Z Z'
    χ J A y E υ g ha hac hB hρ hBρ hB' hρ' hBρ' hz hs hl hf i hi b hb hcell
  let I : FlowArgument N S := ⟨J.toFlowBase, A, E⟩
  let V := 𝔖.linkData n Y₀ J
  let M := 𝔖.D'.minimiserAt hG 𝔖.Y Z I.data
  let M' := 𝔖.D'.minimiserAt hG 𝔖.Y Z' V
  let u := fun x ↦ υ (bc 𝔖.D'.toDomSeq x)
  obtain ⟨hd, heq⟩ := hl.link _ (fun _ ↦ 1) Z' V 0 hz
    (fun _ _ ↦ ⟨G.complexified.one_mem, by simp⟩) (by rwa [add_zero])
    (fun j hj d _ _ ↦ by simp [V, ComplexData.transform, hj])
  have heq' := heq y g hf.eq_expMul
  have hmove : EqOnBondsIn 𝔖.Y M' (M.gauge u) := by
    intro d hd'
    refine (heq' d hd').trans ?_
    rw [Config.gauge, ← hf.eq_expMul d hd', Config.gauge, Config.gauge]
    simp only [one_mul, mul_inv_rev, inv_inv, u, M, I]
    group
  have h₁ := hav hL hm 𝔖.D' hR _ hY _ Z ha hac hB hρ hBρ I.data hf.isDefined i hi b hb hcell
  have h₂ := hav hL hm 𝔖.D' hR _ hY _ Z' ha hac hB' hρ' hBρ' V hd i hi b hb hcell
  obtain ⟨-, hx, hy⟩ := (DomainSeq.mem_layerBonds _).1 hb
  have hbc {z} (h : (S.cells i hi).centre z ∉ 𝔖.D'.Ω (i + 1)) :
      u ((S.cells i hi).centre z) = υ ((S.cells i hi).centre z) :=
    congrArg υ (bc_eq_self_of_inLat _ (inLat_of_le (DomainSeq.sc_le_of_notMem h)
      (CubeGrid.inLat_centre (S.cells_side i hi) z)))
  rw [Scales.complexAverages_of_le _ hi] at h₁ h₂
  change S.complexAverage i hi M b.1 b.2 = I.data i b.1 b.2 at h₁
  refine h₂.symm.trans ((Scales.complexAverage_congr (hmove.mono hcell)).trans ?_)
  rw [Scales.complexAverage_gauge, Config.gauge, h₁]
  exact congrArg₂ (fun a b' : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ a * I.data i b.1 b.2 * b'⁻¹)
    (hbc hx) (hbc hy)

/-- At zero outer field and zero incoming exponent, the normalisation
of `eq:link-move` requires the argument transport to preserve the
original boundary datum. The condition concerns each bond separately. -/
theorem exists_normalisedLink_zero (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
    ∀ {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R] [NeZero R']
      {𝔖 : LocalisedSetting he R he' R'}, 2 * S.L ≤ R' * S.L ^ e' → 𝔖.D'.HasCollar 𝔖.Y →
    ∀ {ν : FlowNumbers} {n : ℕ} {Y₀ : Finset (Site S.size)} {ϑcol ϑf ϑ Cl Cfl cg τ₀ s t : ℝ}
      {Cβ : ℝ → ℝ} {U : SupportField G 𝔖.X} {Z Z' : MinimiserCentre G S}
      {χ : Site S.size → ℝ} {J : LinkArgument N S} {A y : Form1 N S.size}
      {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) S}
      {υ g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
    0 ≤ ν.a₀v → ν.a₀v ≤ c → 0 ≤ Z.bound → Z.radius ≤ c → Z.bound * Z.radius ≤ c →
    0 ≤ Z'.bound → Z'.radius ≤ c → Z'.bound * Z'.radius ≤ c →
    𝔖.IsLinkCentre hr hG ν ϑf U (fun _ ↦ 1) Z' → s ≤ ϑ →
    𝔖.IsChainLink n Y₀ hr hG ν ϑcol ϑf ϑ Cl U Z χ τ₀ s J A E υ →
    𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t τ₀ ⟨J.toFlowBase, A, E⟩ y g →
    J.outer = 0 → J.exponent = (fun _ _ _ ↦ 0) →
    ∀ i hi, ∀ b ∈ 𝔖.boundaryBonds n Y₀ i hi, S.bondCells hi b ⊆ 𝔖.Y →
    let x := (S.cells i hi).centre b.2
    let z := (S.cells i hi).centre (b.2 + unit _ b.1)
    let u := fun v : Site S.size ↦ blockChainTransport 𝔖.D.toSeqDom
      (J.before.cast 𝔖.D.size_eq_N0) (v.cast 𝔖.D.size_eq_N0)
    (∀ d ∈ bondsIn (S.bondCells hi b), J.inner d.1 d.2 = 0) →
    υ x = u x * 𝔖.D.moveGauge J.outer J.before x →
    υ z = u z * 𝔖.D.moveGauge J.outer J.before z →
    u x * S.complexAverages J.before i b.1 b.2 =
      S.complexAverages J.before i b.1 b.2 * u z := by
  obtain ⟨c, hc, hfac⟩ := exists_linkData_factor hr hG L
  refine ⟨c, hc, ?_⟩
  intro S hL hm e e' R R' he he' _ _ 𝔖 hR hY ν n Y₀ ϑcol ϑf ϑ Cl Cfl cg τ₀ s t Cβ U Z Z'
    χ J A y E υ g ha hac hB hρ hBρ hB' hρ' hBρ' hz hs hl hf ho he₀ i hi b hb hcell
    x z u hinner hx hz'
  have hb' := (Finset.mem_sdiff.1 (Finset.mem_inter.1 hb).1).1
  have h := hfac hL hm hR hY ha hac hB hρ hBρ hB' hρ' hBρ' hz hs hl hf i hi b hb' hcell
  have hxy : b ∈ S.bondsWithin i hi 𝔖.Y := Scales.mem_bondsWithin.2
    ⟨hcell (S.centre_mem_bondCells_left hi b), hcell (S.centre_mem_bondCells_right hi b)⟩
  have he : E i b.1 b.2 = 0 := by
    have hn := hl.dataNorm_le x (Scales.mem_bondsWithin.1 hxy).1
    rw [he₀, dataNorm_zero, ho, unitNormOn_zero, mul_zero, mul_zero, add_zero] at hn
    have hle := (dataNorm_le_iff le_rfl).1 hn i hi b hb' hxy
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right hle (Real.exp_pos _))
  have hmove : EqOnBondsIn (S.bondCells hi b) (expMul (S.spacing 0 : ℂ) A J.config)
      J.before := by
    intro d hd
    have hex := hl.expU_move d (bondsIn_mono (hcell.trans 𝔖.Y_subset_X) hd)
    simp only [ho, Pi.zero_apply, smul_zero, expU_zero, hinner d hd, one_mul] at hex
    exact congrArg (· * J.config d.1 d.2) hex
  have hav := Scales.complexAverage_congr hmove
  rw [← Scales.complexAverages_of_le _ hi, ← Scales.complexAverages_of_le _ hi] at hav
  have hq (v : Site S.size) : 𝔖.D.moveGauge J.outer J.before v = 1 := by
    have hcast : Form1.cast 𝔖.D.size_eq_N0 (0 : Form1 N S.size) = 0 :=
      map_zero (Form1.castₗ 𝔖.D.size_eq_N0)
    rw [ho, DomainSeq.moveGauge, hcast, smul_zero, AverageHolo.moveC_zero,
      principalAdmissibleTransformation_self]
  rw [hq, mul_one] at hx hz'
  rw [linkData, ComplexData.piecewise_apply_of_mem hi hb, ho, DomainSeq.gaugedMove_zero] at h
  change S.complexAverages J.before i b.1 b.2 = υ x *
    (expU (Complex.I • E i b.1 b.2) *
      S.complexAverages (expMul (S.spacing 0 : ℂ) A J.config) i b.1 b.2) * (υ z)⁻¹ at h
  rw [hx, hz', he, smul_zero, expU_zero, one_mul, hav] at h
  exact (eq_mul_inv_iff_mul_eq.mp h).symm

open Filter Topology

omit [CompactSpace G.carrier] in
/-- A real fluctuation about the trivial base, supported on bonds
incident to one site. Its configuration is a pure gauge. -/
theorem exists_linkPureGauge {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
    [NeZero R] [NeZero R'] {𝔖 : LocalisedSetting he R he' R'}
    {Z : MinimiserCentre G S} {ν : FlowNumbers} {ϑ : ℝ}
    (hbase : 𝔖.IsFlowBase hG ν 1 Z 0 ⟨1, 0, 1⟩) (hϑ : 0 < ϑ)
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H ∈ G.lie) (hne : H ≠ 0)
    (n : ℕ) (Y₀ : Finset (Site S.size)) {x z : Site S.size} (hx : x ≠ z) :
    ∃ (J : LinkArgument N S) (v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      𝔖.IsLinkArgument n Y₀ hG ν 1 Z 0 ϑ J ∧ J.outer = 0 ∧ J.inner = 0 ∧
      J.exponent = (fun _ _ _ ↦ 0) ∧ J.before = (1 : Config N S.size).gauge v ∧
      (∀ y, v y ∈ G.carrier) ∧ v x ≠ v z ∧ ∀ w, w ≠ x → v w = 1 := by
  let a := (S.spacing 0 : ℂ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.2 (S.spacing_pos 0).ne'
  let f (y : Site S.size) := if y = x then H else 0
  let F : Form1 N S.size := fun i y ↦ a⁻¹ • (f y - f (y + unit _ i))
  have hF (i y) : F i y ∈ G.lieC := by
    have hf (w) : f w ∈ G.lieC := by
      unfold f
      split_ifs
      exacts [GaugeGroup.lie_subset_lieC hH, (G.lieCSubmodule hG).zero_mem]
    exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem (hf _) (hf _))
  have hsmall : ∀ᶠ t in (𝓝[>] (0 : ℝ) : Filter ℝ), ∀ y w : Site S.size,
      Real.exp (-ν.rate * 𝔖.D'.siteDist y w) *
        (‖Complex.ofReal t‖ * unitNorm 1 F (𝔖.D.spacingAt w) w) < ϑ := by
    refine eventually_all.2 fun y ↦ eventually_all.2 fun w ↦ ?_
    have ht : ContinuousAt (fun t : ℝ ↦ Real.exp (-ν.rate * 𝔖.D'.siteDist y w) *
        (‖Complex.ofReal t‖ * unitNorm 1 F (𝔖.D.spacingAt w) w)) 0 := by fun_prop
    exact (ht.tendsto.eventually (gt_mem_nhds (a := ϑ) (by simpa using hϑ))).filter_mono nhdsWithin_le_nhds
  have htH : ∀ᶠ t in (𝓝[>] (0 : ℝ) : Filter ℝ), ‖Complex.ofReal t • H‖ < Real.log 2 := by
    have ht : ContinuousAt (fun t : ℝ ↦ ‖Complex.ofReal t • H‖) 0 := by fun_prop
    exact (ht.tendsto.eventually (gt_mem_nhds (a := Real.log 2) (by
      simp
      linarith only [Real.log_two_gt_d9]))).filter_mono
      nhdsWithin_le_nhds
  have hbond : ∀ᶠ t in (𝓝[>] (0 : ℝ) : Filter ℝ), ∀ b : Fin 4 × Site S.size,
      S.spacing 0 * ‖Complex.ofReal t • F b.1 b.2‖ < ϑ := by
    refine eventually_all.2 fun b ↦ ?_
    have ht : ContinuousAt (fun t : ℝ ↦ S.spacing 0 * ‖Complex.ofReal t • F b.1 b.2‖) 0 := by
      fun_prop
    exact (ht.tendsto.eventually (gt_mem_nhds (a := ϑ) (by simpa using hϑ))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t, ⟨⟨ht, hlt⟩, htb⟩, ht₀⟩ := (((hsmall.and htH).and hbond).and
    (show ∀ᶠ t in (𝓝[>] (0 : ℝ) : Filter ℝ), 0 < t from self_mem_nhdsWithin)).exists
  let v := fun y ↦ expU (Complex.I • ((t : ℂ) • f y))
  let J : LinkArgument N S := ⟨⟨1, 0, 1⟩, (t : ℂ) • F, 0, 0, fun _ _ _ ↦ 0⟩
  refine ⟨J, v, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · have hzero := (G.lieCSubmodule hG).zero_mem
    refine ⟨hbase, fun b _ ↦ (G.lieCSubmodule hG).smul_mem _ (hF b.1 b.2),
      fun _ _ ↦ hzero, fun _ _ ↦ hzero, fun _ _ _ _ _ ↦ hzero, fun _ _ _ ↦ rfl,
      fun _ _ _ _ _ _ ↦ rfl, ⟨ϑ, 0, (add_zero _).le, ?_, le_rfl,
      fun _ _ _ _ _ ↦ (norm_zero).le⟩, fun b _ ↦ by
        change S.spacing 0 * (‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ + ‖(t : ℂ) • F b.1 b.2‖ +
          ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ + ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖) ≤ ϑ
        rw [norm_zero, zero_add, add_zero, add_zero]
        exact (htb b).le⟩
    intro y _
    simp only [J, SupportField.toConfig_extend_one_one, ← unitNormOn_plusSites,
      unitNormOn_zero, add_zero]
    refine (unitNormOn_le_iff hϑ.le).2 fun w _ ↦ ?_
    have hp := unitNorm_add_smul_le (U := (1 : Config N S.size)) (c := 0) (x := w)
      (𝔖.D.spacingAt_pos w).le F (t : ℂ)
    rw [zero_add, unitNorm_zero, zero_add] at hp
    exact (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le).trans (ht y w).le
  · funext i y
    change expU ((Complex.I * a) • ((t : ℂ) • (a⁻¹ • (f y - f (y + unit _ i))))) * 1 =
      v y * 1 * (v (y + unit _ i))⁻¹
    rw [mul_one, mul_one, smul_smul, smul_smul,
      show Complex.I * a * (t : ℂ) * a⁻¹ = Complex.I * t by field_simp]
    unfold v f
    split_ifs <;> simp [mul_smul, RetainedSmallField.expU_neg]
  · intro y
    apply GaugeGroup.expU_I_smul_mem
    rw [Complex.coe_smul]
    refine (G.lieSubmodule hG).smul_mem _ ?_
    unfold f
    split_ifs
    exacts [hH, (G.lieSubmodule hG).zero_mem]
  · intro he
    have he' : expU (Complex.I • ((t : ℂ) • H)) = 1 := by simpa [v, f, Ne.symm hx] using he
    have he₀ := neg_I_smul_LogM_expU hlt
    rw [he', Units.val_one, LogM_one, smul_zero] at he₀
    exact (smul_ne_zero (Complex.ofReal_ne_zero.2 ht₀.ne') hne) he₀.symm
  · intro w hw
    simp [v, f, hw]

/-- A boundary bond has at least one end which is not a point of the
original determining set. If a coarser end is a determining point,
the other end belongs to its block. -/
theorem normalisedLink_end {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
    {𝔖 : LocalisedSetting he R he' R'} {n i : ℕ} {hi : i ≤ S.k}
    {Y₀ : Finset (Site S.size)} {b : Fin 4 × Site (S.cellNum i)}
    (hb : b ∈ 𝔖.boundaryBonds n Y₀ i hi) :
    let x := (S.cells i hi).centre b.2
    let z := (S.cells i hi).centre (b.2 + unit _ b.1)
    x ≠ z ∧ (bc 𝔖.D.toDomSeq x ≠ x ∨ bc 𝔖.D.toDomSeq z ≠ z) := by
  intro x z
  have hx : x ≠ z := by
    have : Fact (1 < S.cellNum i) := ⟨S.two_le_cellNum i⟩
    intro heq
    have he : b.2 = b.2 + unit _ b.1 := CubeGrid.centre_injective heq
    have hu : unit (S.cellNum i) b.1 = 0 := add_left_cancel (he.symm.trans (add_zero _).symm)
    simpa [unit] using congrFun hu b.1
  refine ⟨hx, ?_⟩
  by_contra! h
  let D := 𝔖.D.toDomSeq
  have hnear {y w : Site S.size} (hy : bc D y = y) (hw : bc D w = w)
      (hd : dinf y w ≤ S.L ^ i) (hs : y ∈ 𝔖.D.Ω (i + 1)) : w = y := by
    have hj : i + 1 ≤ D.sc y := (D.mem_iff y _).1 hs
    have hh : S.L ^ i ≤ half D.L (D.sc y) := by
      have hl : 3 * S.L ^ i ≤ S.L ^ (D.sc y) :=
        (Nat.mul_le_mul_right _ S.three_le_L).trans
          ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right S.L_pos hj))
      have ht := two_half_add_one S.odd_L (D.sc y)
      have hp := pow_pos S.L_pos i
      change S.L ^ i ≤ half S.L _
      omega
    rw [dinf_comm] at hd
    have hu : InLat D.L (D.sc y) y := (mem_detB_iff_inLat D _).1 ((mem_detB_iff_bc_eq D _).2 hy)
    have hb' : bc D w = bc D y := by
      apply (fiber_eq D y w).2
      rw [hy]
      exact funext fun μ ↦ (eq_cen1 D.L_odd (D.dvd_N (D.sc_le y)) (hu μ)
        (dinf_le_iff.1 (hd.trans hh) μ)).symm
    rwa [hw, hy] at hb'
  have hd : dinf x z ≤ S.L ^ i := ((S.cells i hi).dinf_centre_add_unit_le b.2 b.1).trans_eq
    (S.cells_side i hi)
  obtain ⟨hl, hn⟩ := Finset.mem_sdiff.1 (Finset.mem_inter.1 hb).1
  exact hn ((𝔖.D.mem_layerBonds).2 ⟨((𝔖.D'.mem_layerBonds).1 hl).1.imp
    (𝔖.Ω_subset i ·) (𝔖.Ω_subset i ·), fun hy ↦ hx (hnear h.1 h.2 hd hy).symm,
    fun hy ↦ hx (hnear h.2 h.1 ((dinf_comm z x).trans_le hd) hy)⟩)

/-- On every boundary bond in the support, the
normalisation after `eq:link-move` is incompatible with `linkData`.
Even at the trivial base there is an admissible argument at which
the two prescribed values cannot both hold. -/
theorem exists_not_normalisedLink (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ)
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H ∈ G.lie) (hne : H ≠ 0) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
    ∀ {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R] [NeZero R']
      {𝔖 : LocalisedSetting he R he' R'}, 2 * S.L ≤ R' * S.L ^ e' → 𝔖.D'.HasCollar 𝔖.Y →
    ∀ {ν : FlowNumbers} {n : ℕ} {Y₀ : Finset (Site S.size)} {ϑcol ϑf ϑ Cl Cfl cg : ℝ}
      {Cβ : ℝ → ℝ} {Z : MinimiserCentre G S} {χ : Site S.size → ℝ},
    0 ≤ ν.a₀v → ν.a₀v ≤ c → 0 ≤ Z.bound → 0 ≤ Z.radius → Z.radius ≤ c → Z.bound * Z.radius ≤ c →
    Z.data = 1 → Z.field = 1 → 𝔖.IsReferenceCentre hr hG ν 1 Z →
    0 ≤ ϑcol → 0 ≤ ϑf → 0 < ϑ → 𝔖.HasCollarFlow hr hG ν ϑcol Cfl cg Cβ →
    ∀ {A E υ}, 𝔖.IsChainLinkMap n Y₀ hr hG ν ϑcol ϑf ϑ Cl 1 Z χ A E υ →
    ∀ i hi, ∀ b ∈ 𝔖.boundaryBonds n Y₀ i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
    let x := (S.cells i hi).centre b.2
    let z := (S.cells i hi).centre (b.2 + unit _ b.1)
    let D := 𝔖.D
    ∃ J, 𝔖.IsLinkArgument n Y₀ hG ν 1 Z 0 ϑ J ∧ J.outer = 0 ∧
      ∃ y, (y = x ∨ y = z) ∧ υ J y ≠ blockChainTransport D.toSeqDom
        (J.before.cast D.size_eq_N0) (y.cast D.size_eq_N0) * D.moveGauge J.outer J.before y := by
  obtain ⟨c, hc, hzero⟩ := exists_normalisedLink_zero hr hG L
  refine ⟨c, hc, ?_⟩
  intro S hL hm e e' R R' he he' _ _ 𝔖 hR hY ν n Y₀ ϑcol ϑf ϑ Cl Cfl cg Cβ Z χ
    ha hac hB hρ₀ hρ hBρ hd hf hZ hcol hϑf hϑ hflow A E υ hl i hi b hb hbw x z D
  obtain ⟨hx, hpt⟩ := normalisedLink_end hb
  obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hbw
  have hcell := hY.containsLayerBlocks hR i hi b
    (Finset.mem_sdiff.1 (Finset.mem_inter.1 hb).1).1 hb₁ hb₂
  have hbase := hZ.isBase
  rw [hd, hf] at hbase
  have hbf := isFlowArgument_one (𝔖 := 𝔖) (Z := Z) (ν := ν) hd hf hR hY hbase hρ₀
    (le_refl 0) hcol
  obtain ⟨J, v, hJ, ho, hinner, he₀, hv, hmem, hne', hfix⟩ :
      ∃ (J : LinkArgument N S) (v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
        𝔖.IsLinkArgument n Y₀ hG ν 1 Z 0 ϑ J ∧ J.outer = 0 ∧ J.inner = 0 ∧
        J.exponent = (fun _ _ _ ↦ 0) ∧ J.before = (1 : Config N S.size).gauge v ∧
        (∀ y, v y ∈ G.carrier) ∧ v x ≠ v z ∧ ∀ w, bc D.toDomSeq w = w → v w = 1 := by
    rcases hpt with hp | hp
    · obtain ⟨J, v, hJ, ho, hi', he, hv, hg, hn, hs⟩ :=
        exists_linkPureGauge hbf.isFlowBase hϑ hH hne n Y₀ hx
      exact ⟨J, v, hJ, ho, hi', he, hv, hg, hn, fun w hw ↦ hs w (fun e ↦ hp (e ▸ hw))⟩
    · obtain ⟨J, v, hJ, ho, hi', he, hv, hg, hn, hs⟩ :=
        exists_linkPureGauge hbf.isFlowBase hϑ hH hne n Y₀ hx.symm
      exact ⟨J, v, hJ, ho, hi', he, hv, hg, hn.symm, fun w hw ↦ hs w (fun e ↦ hp (e ▸ hw))⟩
  obtain ⟨y, g, hg⟩ := hflow 0 hcol 1 (isReferenceField_one _ _ le_rfl) Z hZ
  have hlink := hl.isChainLink 0 hϑ.le ϑ le_rfl J hJ
  have hcfl := hg.isCollarFlow _ _ hlink.isFlowArgument
  have hz : 𝔖.IsLinkCentre hr hG ν ϑf 1 (fun _ ↦ 1) Z := by
    refine ⟨hZ.toIsRegularCentre, fun _ _ ↦ G.carrier.one_mem, ?_, hZ.radius_le, hZ.bound_eq⟩
    refine ⟨Data.averages hr ((1 : SupportField G 𝔖.X).extend 1),
      fun _ _ ↦ GaugeGroup.IsMoveOn.self hG hϑf, ?_⟩
    intro j hj d h₁ h₂
    simp only [ComplexData.transform, dite_eq_left hj, one_mul, inv_one, mul_one]
    exact congrArg Subtype.val (hZ.data_eq j hj d h₁ h₂)
  refine ⟨J, hJ, ho, ?_⟩
  by_contra! h
  have hcomm := hzero hL hm hR hY ha hac hB hρ hBρ hB hρ hBρ hz le_rfl hlink hcfl ho he₀
    i hi b hb hcell (fun d _ ↦ by rw [hinner]; rfl) (h x (.inl rfl)) (h z (.inr rfl))
  let k := fun w : Site (SequenceAverages.N0 D.toSeqDom) ↦ v (w.cast D.size_eq_N0.symm)
  let u := fun w : Site S.size ↦ blockChainTransport D.toSeqDom (J.before.cast D.size_eq_N0)
    (w.cast D.size_eq_N0)
  have hu (w : Site S.size) : u w = RetainedSmallField.blockConst D.toSeqDom k
      (w.cast D.size_eq_N0) * (v w)⁻¹ := by
    unfold u
    rw [hv, Config.cast_gauge, Config.cast_one,
      blockChainTransport_gauge D.toSeqDom 1 (WalkFamilies.axialTransportData_oneC G _)
        k (fun _ ↦ hmem _), blockChainTransport_one_of_axial _ (isAxialGauge_one _), mul_one]
    simp only [k, Site.cast_symm_cast]
  have hav : S.complexAverages J.before i b.1 b.2 = v x * (v z)⁻¹ := by
    rw [hv, Scales.complexAverages_of_le _ hi, Scales.complexAverage_gauge,
      Scales.complexAverage_one, Config.gauge, Pi.one_apply, Pi.one_apply, mul_one]
    rfl
  change u x * S.complexAverages J.before i b.1 b.2 =
    S.complexAverages J.before i b.1 b.2 * u z at hcomm
  have hcst (w : Site S.size) : RetainedSmallField.blockConst D.toSeqDom k
      (w.cast D.size_eq_N0) = 1 := by
    let p := determiningBlockOfFine D.toSeqDom (w.cast D.size_eq_N0)
    change v ((crd D.toSeqDom 0 p.val.2).cast D.size_eq_N0.symm) = 1
    rw [← D.emb_centre_bptSite p, D.crd_zero_emb, Site.cast_symm_cast]
    apply hfix
    exact bc_eq_self_of_inLat _ (inLat_of_le (DomainSeq.sc_le_of_notMem
      (Finset.mem_sdiff.1 (D.centre_bptSite_mem p)).2)
      (CubeGrid.inLat_centre (S.cells_side p.val.1 p.2.1) (D.bptSite p)))
  rw [hu, hu, hcst, hcst, hav, one_mul, one_mul, inv_mul_cancel_left] at hcomm
  exact hne' (mul_inv_eq_one.mp (mul_right_cancel (hcomm.symm.trans (one_mul _).symm)))

end CoreLean.WilsonLoop.LocalisedSetting

end
