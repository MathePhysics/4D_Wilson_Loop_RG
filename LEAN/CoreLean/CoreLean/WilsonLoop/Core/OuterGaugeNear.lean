module

public import CoreLean.WilsonLoop.Core.BaseStepGauge
public import CoreLean.WilsonLoop.Core.ChainLinkTheorem
public import CoreLean.WilsonLoop.Core.LinkCharts
public import CoreLean.WilsonLoop.Core.OperationCouplings
public import CoreLean.WilsonLoop.Core.OuterNearSource
public import CoreLean.WilsonLoop.Core.OuterOperationSecond
public import CoreLean.WilsonLoop.Core.OuterOperationSetup
public import CoreLean.WilsonLoop.Core.OuterRowRadii
public import CoreLean.WilsonLoop.Core.SecondOutputBounds
public import CoreLean.WilsonLoop.Core.SecondTransform
public import CoreLean.WilsonLoop.Core.SiteRoom

/-!
# The transformation of the second link next to the old region

Core, `prop:second-configuration`, `lem:second-pair-frame`, `prop:third-pair`(iv): `k₂ = hυg₂⁻¹`, where next to the old region `h` is the gauge `v₀` of the boxes and `υ = 1`. The transformation `g₂` is close to that of the base, with the error of the sources, which are at most a multiple of `(a_h/a_n)ρ_{0,n}` there. That of the base is
as close to `1` as its form is small on a block of the unit `a_h`, and the form is at most `ς` in the unit `a_n`.

* `forSmall_outerGaugeNear`: at the members and at the centre `k₂` is, within `9M_c a_h` of the old region, close to `v₀` in the unit of this region.
* `forSmall_outerGaugeRegion`: in the components `k₂` is close to the group, with any multiple of the room of the rotations.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages RetainedVariational ParamExp Transports SmallFieldBlocks AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

open OperationFamily

/-- **The transformation of the second link next to the old region** (Core, `prop:third-pair`(iv), `lem:second-pair-frame`): within `9M_c a_h` of the old region, at the members and at the centre, `k₂` is close to the gauge `v₀` of the boxes, with a small multiple of `ρ_{1,h}`. The facts on the reference centre of the second link are those of
`forSmall_outerCentres`. -/
theorem forSmall_outerGaugeNear (B : OperationBase G) {κ : OperationConstants G B → ℝ} (hκ : ∀ K, 0 < κ K) : ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ ∀ (L : S.SecondLink) (B₃ : ℝ),
    S.setting₂.D'.MinimiserUniquenessHyp B.hr S.setting₂.Y B.hG K.ν.a₀v K.ν.a₁v B₃ → S.setting₂.D'.HasCollar S.setting₂.Y →
    (∀ x ∈ S.setting₂.X, ∀ m < S.setting₂.D.toDomSeq.sc x, (TransportRule.mean C.toScales B.hr B.hG).chainStep B.hr (S.base₂.extend 1) m x = 1) →
    S.setting₂.IsReferenceCentre B.hr B.hG K.ν S.base₂ L.Zr →
    ∀ x ∈ S.A.outerReadingSet, x ∈ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (9 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old) →
      (∃ e ∈ G.lieC, ‖e‖ ≤ S.small (κ K) ∧ L.kc₂ x = expU (Complex.I • e) * L.v₀ (bc S.setting₂.D'.toDomSeq x)) ∧
        ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∃ e ∈ G.lieC, ‖e‖ ≤ S.small (κ K) ∧ L.k₂ (y * Complex.I) x = expU (Complex.I • e) * L.v₀ (bc S.setting₂.D'.toDomSeq x) := by
  obtain ⟨r₀, hr₀, hexp⟩ := G.exists_lieC_eq_expU_of_near
  obtain ⟨D, hD, hsrc⟩ := forSmall_nearSource B (δ := fun _ ↦ 1) fun _ ↦ one_pos
  obtain ⟨Kb, hc, hKb, hblock⟩ := (LocalisedSetting.exists_norm_gauge_block (N := N) B.hr B.hG B.L).choose_spec
  have hcf : flowGaugeRadius B.hr B.hG B.L ≤ (LocalisedSetting.exists_norm_gauge_block (N := N) B.hr B.hG B.L).choose := flowGaugeRadius_le_gaugeBlock B.hr B.hG B.L
  obtain ⟨c, hce⟩ : ∃ c : ℝ, c = (LocalisedSetting.exists_norm_gauge_block (N := N) B.hr B.hG B.L).choose := ⟨_, rfl⟩
  rw [← hce] at hc hcf hblock
  obtain ⟨E, hE⟩ : ∃ E : OperationConstants G B → ℝ, ∀ K, E K = 1 + 2 * (K.m.cg * D K + Kb * K.Cς) := ⟨_, fun _ ↦ rfl⟩
  have hE₁ (K : OperationConstants G B) : 1 ≤ E K := by
    rw [hE]
    linarith only [mul_nonneg K.hm.1 (hD K).le, mul_nonneg hKb.le K.hCς]
  have hE₀ (K : OperationConstants G B) : 0 < E K := one_pos.trans_le (hE₁ K)
  have hCα₀ (K : OperationConstants G B) : 0 < K.Cα := one_pos.trans_le K.hCα
  have hCς₀ (K : OperationConstants G B) : 0 < 1 + K.Cς := by linarith only [K.hCς]
  have hδ (K : OperationConstants G B) : 0 < min (min (1 / 4) (r₀ / 2) / E K) (c / (1 + K.Cς)) := lt_min (div_pos (lt_min (by norm_num) (half_pos hr₀)) (hE₀ K)) (div_pos hc (hCς₀ K))
  have hτ (K : OperationConstants G B) : 0 < κ K / (8 * E K * K.Cα) := div_pos (hκ K) (mul_pos (mul_pos (by norm_num) (hE₀ K)) (hCα₀ K))
  have hbase : ForSmallOperations B fun {_ _ _ _ _ _ _ _} S ↦ S.t₀ ≤ c ∧ S.τ₀ ≤ c :=
    ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, c, le_rfl, one_pos, hc, fun T f c' ϖ _ _ _ _ _ _ _ ↦ ⟨1 / 2, by norm_num, by norm_num, fun γ _ _ _ _ _ n S ht hτ _ ↦ ⟨S.ht₁.trans ht, hτ⟩⟩⟩⟩
  refine (((hsrc.and hbase).and (forSmall_sizes B hδ)).and ((forSmall_operationDepth B hτ).and (forSmall_constants B 0 one_pos))).mono ?_
  intro K T f c' ϖ a C n S ⟨⟨⟨hsrc, htc, hτc⟩, _, _, hsz⟩, hdep, hMc, _, _⟩ L B₃ huni hcol hax hZr x hx hxn
  have h𝔫 : S.A.𝔫.MinimiserSetting B.Kₘ B.hr B.hG K.eMc := S.minimiserSetting hMc
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  obtain ⟨hD₁, hD₁₂, hD₂₃, -⟩ := hg.outerStageDomains (D := S.D) hst
  have hos : x ∈ S.outerSites := by
    have h : x ∈ S.A.Y₁ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport) := (mem_bondsIn.1 ((hg.outerStageMargins (D := S.D) hst x hx).1 0)).1
    rw [← hD₁] at h
    exact h
  have hxY : x ∈ S.setting₂.Y := Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨hD₁₂ (hD₁ ▸ (Finset.mem_inter.1 hos).1), Finset.mem_compl.1 (Finset.mem_inter.1 (Finset.mem_inter.1 hos).2).1⟩, (Finset.mem_inter.1 (Finset.mem_inter.1 hos).2).2⟩
  have hfar : ∀ w ∉ S.Y₂, 6 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n) + 3 * C.L ^ n < dinf x w := Label.TermPieceChain.outerStageBoundary (A := S.A) (D := S.D) (x := x) hst hx
  have hold : S.old < n := S.lt
  have hL₀ : 0 < C.L := C.L_pos
  have hV := S.hΦ.valid
  -- the numbers
  obtain ⟨w₀, hw₀, hxw⟩ := mem_siteNbhd.1 hxn
  have hne : S.ξ.treated.Nonempty := by
    obtain ⟨X, hX, -⟩ := mem_chainNbhd.1 hw₀
    exact ⟨X, hX⟩
  have hsp (i : ℕ) : 0 < C.spacing i := C.spacing_pos i
  have hρn := hsz n le_rfl
  have hρh := hsz S.old hold.le
  obtain ⟨ω, hω⟩ : ∃ ω, ω = C.spacing S.old / C.spacing n * S.Φ.ρ.ρ₀ n := ⟨_, rfl⟩
  have hra : 0 ≤ C.spacing S.old / C.spacing n := (div_pos (hsp _) (hsp _)).le
  have hra₁ : C.spacing S.old / C.spacing n ≤ 1 := (div_le_one (hsp n)).2 (C.toScales.spacing_monotone hold.le)
  have hω₀ : 0 ≤ ω := hω ▸ mul_nonneg hra hρn.1.1.le
  have hωδ : ω ≤ min (min (1 / 4) (r₀ / 2) / E K) (c / (1 + K.Cς)) := hω ▸ (mul_le_of_le_one_left hρn.1.1.le hra₁).trans hρn.1.2
  have hEω : E K * ω ≤ min (1 / 4) (r₀ / 2) := (le_div_iff₀' (hE₀ K)).1 (hωδ.trans (min_le_left _ _))
  have hEω₁ : E K * ω ≤ 1 / 4 := hEω.trans (min_le_left _ _)
  have hEω₂ : E K * ω ≤ r₀ / 2 := hEω.trans (min_le_right _ _)
  have hCω : K.Cς * ω ≤ c := by
    have h : (1 + K.Cς) * ω ≤ c := (le_div_iff₀' (hCς₀ K)).1 (hωδ.trans (min_le_right _ _))
    linarith only [h, hω₀]
  have hωκ : 4 * (E K * ω) ≤ S.small (κ K) := by
    have h₁ : S.Φ.ρ.ρ₀ n ≤ 2 ^ (n - S.old) * S.Φ.ρ.ρ₀ S.old := (hV.growth₀ S.old n hold).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) (by norm_num)) hρh.1.1.le)
    have h₂ : ω ≤ κ K / (8 * E K * K.Cα) * S.Φ.ρ.ρ₀ S.old := by
      rw [hω]
      refine (mul_le_mul_of_nonneg_left h₁ hra).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hdep hne) hρh.1.1.le
    have hρCα : S.Φ.ρ.Cα = K.Cα := by rw [S.hρ]; rfl
    obtain ⟨-, -, -, hρr⟩ := hV.outer_narrow_numbers (by rw [S.hρ]; rfl) (by rw [S.hρ]; rfl) n
    have h₃ : S.Φ.ρ.ρ₀ S.old ≤ K.Cα * S.Φ.ρ.ρ₁ S.old := hρCα ▸ hV.ρ₀_le S.old
    have h₄ : ω ≤ κ K / (8 * E K * K.Cα) * (K.Cα * S.Φ.ρ.ρ₁ S.old) := h₂.trans (mul_le_mul_of_nonneg_left h₃ (hτ K).le)
    have hE0 : E K ≠ 0 := (hE₀ K).ne'
    have hC0 : K.Cα ≠ 0 := (hCα₀ K).ne'
    calc 4 * (E K * ω) ≤ 4 * (E K * (κ K / (8 * E K * K.Cα) * (K.Cα * S.Φ.ρ.ρ₁ S.old))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₄ (hE₀ K).le) (by norm_num)
      _ = κ K * (1 / 2 * S.Φ.ρ.ρ₁ S.old) := by
        field_simp
        ring
      _ ≤ S.small (κ K) := mul_le_mul_of_nonneg_left (hρr S.old) (hκ K).le
  -- the block of `x` in the sequence of the second link
  obtain ⟨-, hxs⟩ := S.A.h𝒳.sc_chainOldSeq_le_of_mem_siteNbhd S.A.hL S.A.𝔫.eMc_add_two_le (siteNbhd_mono (Finset.Subset.refl _) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num : 9 ≤ 10))) hxn)
  obtain ⟨i, hsx⟩ : ∃ i, S.setting₂.D'.toDomSeq.sc x = i := ⟨_, rfl⟩
  have hi₀ : i ≤ S.old := by
    rw [← hsx]
    exact (hg.outerReadingUnits (hD₁ ▸ hD₁₂) hx).2.trans_le hxs
  have hi : i ≤ C.k := (hi₀.trans hold.le).trans S.ℓ.ord_le
  have hLi : C.L ^ i ≤ C.L ^ S.old := Nat.pow_le_pow_right hL₀ hi₀
  have hMc₁ : 1 ≤ C.L ^ S.A.𝔫.toBoundaryParams.eMc := Nat.one_le_pow _ _ hL₀
  have hnear (z : Site C.size) (hz : dinf x z ≤ C.L ^ i) : dinf z w₀ ≤ 10 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old := by
    have h₁ : dinf z w₀ ≤ dinf z x + dinf x w₀ := dinf_triangle z x w₀
    have h₂ : C.L ^ S.old ≤ C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old := Nat.le_mul_of_pos_left _ hMc₁
    rw [dinf_comm z x] at h₁
    have h₃ : 10 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old = 9 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old + C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old := by ring
    rw [h₃, Nat.add_comm]
    exact h₁.trans (Nat.add_le_add (hz.trans (hLi.trans h₂)) hxw)
  have hnear' (z : Site C.size) (hz : dinf x z ≤ C.L ^ i) : z ∈ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (10 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old) := mem_siteNbhd.2 ⟨w₀, hw₀, hnear z hz⟩
  have hbx : dinf x (bc S.setting₂.D'.toDomSeq x) ≤ C.L ^ i := hsx ▸ (dinf_bc_lt S.setting₂.D'.toDomSeq x).le
  have hbR : bc S.setting₂.D'.toDomSeq x ∈ S.ℓ.chainReducedRegion S.ops S.ξ.treated := by
    refine S.A.h𝒳.chainNbhd_three_subset_chainReducedRegion ?_
    have hd : dinf w₀ (bc S.setting₂.D'.toDomSeq x) ≤ C.M * C.R (S.old + 1) * C.L ^ (S.old + 1) := by
      rw [dinf_comm]
      refine (hnear _ hbx).trans ?_
      have h₁ : C.L ^ (S.A.𝔫.toBoundaryParams.eMc + 1) ≤ C.M := Nat.pow_le_pow_right hL₀ ((Nat.le_succ _).trans (S.A.𝔫.eMc_add_two_le : S.A.𝔫.toBoundaryParams.eMc + 2 ≤ C.eM))
      have hL28 : 28 ≤ C.L := S.A.hL
      calc 10 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old ≤ C.L * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ = C.L ^ (S.A.𝔫.toBoundaryParams.eMc + 1) * 1 * C.L ^ S.old := by rw [pow_succ', mul_one]
        _ ≤ C.M * C.R (S.old + 1) * C.L ^ (S.old + 1) := Nat.mul_le_mul (Nat.mul_le_mul h₁ (Nat.one_le_pow _ _ hL₀)) (Nat.pow_le_pow_right hL₀ (Nat.le_succ _))
    obtain ⟨X, hX, hbX⟩ := S.A.h𝒳.exists_mem_oldNbhd_three hw₀ hd
    exact mem_chainNbhd.2 ⟨X, hX, hbX⟩
  have hςρ : S.ς ≤ K.Cς * S.Φ.ρ.ρ₀ n := S.hς
  -- one second link
  have hone {B' : FlowBase N C.toScales} {𝔄 : Form1 N C.size} {A : S.ℓ.ChainArguments N} {y₃ 𝒜 y₂ : Form1 N C.size} {u₀ k₃ h υ g₂ k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {J : LinkArgument N C.toScales} {E' : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
      (O : S.A.h𝒳.IsSecondOutput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ L.Zr S.centre S.ℓ.linkSupport K.m.Cfl K.m.Cl S.e₃ K.m.C₂₈ K.m.ϑcol K.m.ϑf K.m.ϑ K.m.cg K.m.Cβ S.t₀ S.τ₀ S.ς B' 𝔄 A L.h₀ L.v₀ L.A₀ L.θ u₀ y₃ k₃ L.χ₂ J h 𝒜 E' υ y₂ g₂ k₂)
      (hk : k₂ = fun x ↦ h (bc S.setting₂.D'.toDomSeq x) * υ (bc S.setting₂.D'.toDomSeq x) * (g₂ x)⁻¹) (I : S.A.h𝒳.IsSecondInput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ S.centre S.t₀ S.τ₀ S.ς B' 𝔄 A y₃ k₃ J)
      (Hf : S.A.h𝒳.HasSecondFrame S.A.hL S.A.𝔫 K.ν S.D.Y₂ S.centre.base K.m.C₄₀ S.t₀ S.τ₀ S.ς L.v₀ L.A₀ B' 𝒜 E' y₂ h)
      (hs : ∀ z ∈ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (10 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old), S.setting₂.linkSource K.ν.rate K.ν.βd S.realField 𝒜 E' z ≤ D K * ω) :
      ∃ e ∈ G.lieC, ‖e‖ ≤ S.small (κ K) ∧ k₂ x = expU (Complex.I • e) * L.v₀ (bc S.setting₂.D'.toDomSeq x) := by
    have hτ₀ : 0 ≤ S.τ₀ := I.base_nonneg
    have hτς : S.τ₀ ≤ S.ς := by
      obtain ⟨m₃, m₂, -, k₃, k₂, -, k⟩ := I.exists_le
      linarith only [k₃, k₂, k, S.ht₀]
    have hυ : υ (bc S.setting₂.D'.toDomSeq x) = 1 := Label.AreSmallOld.boundaryFactor_eq_one O.chainLink hxY hfar
    -- the error of the sources
    have hθ : ‖((g₂ x * (J.gauge x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ K.m.cg * (D K * ω) := by
      have h₁ := O.collarFlow.norm_gauge_sub_one_le x hxY (D K * ω) fun z _ hb ↦ (LocalisedSetting.weightedUnitNorm_add_dataNorm_le_linkSource K.hν.2.2.1).trans (hs z (hnear' z (DomainSeq.cubeOf_eq_of_bc_eq hi hsx hb).2))
      exact h₁.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right K.hm.1 ((div_le_one (S.setting₂.D.spacingAt_pos _)).2 (S.setting₂.spacingAt_le _))) (mul_nonneg (hD K).le hω₀))
    -- the base
    have hg₀ : AnchorBound (J.gauge x) (Kb * (K.Cς * ω)) := by
      refine (hblock S.hCL S.setting₂ K.ν B₃ huni hcol (by rw [K.hν.1]; exact B.Kₘ.a₀v_pos.le) (by rw [K.hν.1]; exact B.ha₀.trans hcf) S.base₂ L.Zr S.t₀ S.τ₀ J.toFlowBase I.isReferenceField S.ht₀ htc hax hZr L.centre_le.1 (L.centre_le.2.trans hcf) O.linkArgument.isFlowBase hτc
        x hxY i hi hsx _ rfl).1 (K.Cς * ω) (mul_nonneg K.hCς hω₀) hCω fun b hb ↦ ?_
      have hb₁ : (C.cells i hi).cubeOf b.2 = (C.cells i hi).cubeOf x := CubeGrid.mem_sites.1 (mem_bondsIn.1 hb).1
      have hb₂ : dinf x b.2 ≤ C.L ^ i := by
        rw [dinf_comm]
        exact C.toScales.dinf_le_of_cubeOf_eq hi hb₁
      have hbr : b.2 ∈ S.ℓ.treatedRegion S.ξ.treated := (S.A.h𝒳.sc_chainOldSeq_le_of_mem_siteNbhd S.A.hL S.A.𝔫.eMc_add_two_le (hnear' b.2 hb₂)).1
      have hbY : b.2 ∈ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).Y := by
        refine Finset.mem_inter.2 ⟨hD₂₃ (by_contra fun h ↦ ?_), Finset.mem_union_right _ hbr⟩
        have h₁ := hfar b.2 fun h' ↦ h ((C.pi n S.ℓ.ord_le).subset_enlargeSites 1 _ h')
        have h₂ : C.L ^ i ≤ C.L ^ n := Nat.pow_le_pow_right hL₀ (hi₀.trans hold.le)
        omega
      have hu : C.spacing n * ‖B'.form b.1 b.2‖ ≤ S.τ₀ := by
        have h₁ := (mul_norm_le_unitNorm (((S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).D.spacingAt_pos b.2).le) b.1).trans (I.isBaseRep.unitNorm_le b.2 hbY)
        have h₂ : (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).D.spacingAt b.2 = C.spacing n := congrArg C.spacing (S.A.h𝒳.sc_chainNewSeq_of_mem S.A.hL hbr)
        rwa [h₂] at h₁
      have hJ : J.toFlowBase.form b.1 b.2 = B'.form b.1 b.2 := congrFun (congrFun I.form_eq b.1) b.2
      rw [hJ]
      calc C.spacing i * ‖B'.form b.1 b.2‖ ≤ C.spacing S.old * ‖B'.form b.1 b.2‖ := mul_le_mul_of_nonneg_right (C.toScales.spacing_monotone hi₀) (norm_nonneg _)
        _ = C.spacing S.old / C.spacing n * (C.spacing n * ‖B'.form b.1 b.2‖) := by rw [← mul_assoc, div_mul_cancel₀ _ (hsp n).ne']
        _ ≤ C.spacing S.old / C.spacing n * (K.Cς * S.Φ.ρ.ρ₀ n) := mul_le_mul_of_nonneg_left (hu.trans (hτς.trans hςρ)) hra
        _ = K.Cς * ω := by rw [hω]; ring
    -- the product
    have hcg₀ : 0 ≤ K.m.cg * (D K * ω) := mul_nonneg K.hm.1 (mul_nonneg (hD K).le hω₀)
    have hKb₀ : 0 ≤ Kb * (K.Cς * ω) := mul_nonneg hKb.le (mul_nonneg K.hCς hω₀)
    have hsum : 2 * (K.m.cg * (D K * ω)) + 2 * (Kb * (K.Cς * ω)) ≤ E K * ω := by
      have h : E K * ω = ω + (2 * (K.m.cg * (D K * ω)) + 2 * (Kb * (K.Cς * ω))) := by rw [hE]; ring
      linarith only [h, hω₀]
    have hg₂ : ‖(g₂ x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ E K * ω := by
      obtain ⟨t, ht⟩ : ∃ t : (Matrix (Fin N) (Fin N) ℂ)ˣ, t = g₂ x * (J.gauge x)⁻¹ := ⟨_, rfl⟩
      have e : g₂ x = t * J.gauge x := by rw [ht, inv_mul_cancel_right]
      rw [← ht] at hθ
      have e₂ : ((t * J.gauge x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1 = ((t : Matrix (Fin N) (Fin N) ℂ) - 1) * ((J.gauge x : Matrix (Fin N) (Fin N) ℂ) - 1) + ((t : Matrix (Fin N) (Fin N) ℂ) - 1) + ((J.gauge x : Matrix (Fin N) (Fin N) ℂ) - 1) := by
        rw [Units.val_mul]
        noncomm_ring
      rw [e, e₂]
      have h₁ : ‖((t : Matrix (Fin N) (Fin N) ℂ) - 1) * ((J.gauge x : Matrix (Fin N) (Fin N) ℂ) - 1)‖ ≤ K.m.cg * (D K * ω) * 1 := (norm_mul_le _ _).trans (mul_le_mul hθ (hg₀.1.trans (by linarith only [hsum, hcg₀, hKb₀, hEω₁])) (norm_nonneg _) hcg₀)
      have h₂ := norm_add_le (((t : Matrix (Fin N) (Fin N) ℂ) - 1) * ((J.gauge x : Matrix (Fin N) (Fin N) ℂ) - 1) + ((t : Matrix (Fin N) (Fin N) ℂ) - 1)) ((J.gauge x : Matrix (Fin N) (Fin N) ℂ) - 1)
      have h₃ := norm_add_le (((t : Matrix (Fin N) (Fin N) ℂ) - 1) * ((J.gauge x : Matrix (Fin N) (Fin N) ℂ) - 1)) ((t : Matrix (Fin N) (Fin N) ℂ) - 1)
      have h₄ := hg₀.1
      linarith only [h₁, h₂, h₃, h₄, hθ, hsum, hKb₀]
    have hg₂' : ‖(((g₂ x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * (E K * ω) := Units.norm_inv_sub_one_le_two_mul (g₂ x) hg₂ (hEω₁.trans (by norm_num))
    -- in the gauge of the boxes
    have hv₀ : L.v₀ (bc S.setting₂.D'.toDomSeq x) ∈ G.carrier := Hf.gauge_mem _
    obtain ⟨v, hv⟩ : ∃ v, v = L.v₀ (bc S.setting₂.D'.toDomSeq x) := ⟨_, rfl⟩
    have hkv : k₂ x = v * (g₂ x)⁻¹ * v⁻¹ * v := by
      rw [hk]
      dsimp only
      rw [hυ, mul_one, Hf.gauge_eq _ hbR, ← hv, inv_mul_cancel_right]
    rw [← hv] at hv₀ ⊢
    have hm : v * (g₂ x)⁻¹ * v⁻¹ ∈ G.complexified ⊔ G.carrier := mul_mem (mul_mem (Subgroup.mem_sup_right hv₀) (Subgroup.mem_sup_left (inv_mem (O.collarFlow.gauge_mem x hxY)))) (Subgroup.mem_sup_right (inv_mem hv₀))
    have hn : ‖((v * (g₂ x)⁻¹ * v⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * (E K * ω) := (LatticePaths.norm_conj_sub_one' (h := (g₂ x)⁻¹) (G.unitary _ hv₀)).trans_le hg₂'
    obtain ⟨l, hl, hln, e⟩ := hexp (by linarith only [mul_nonneg (hE₀ K).le hω₀]) (by linarith only [hEω₂]) hm hn
    exact ⟨l, hl, hln.trans (by linarith only [hωκ]), by rw [hkv, e]⟩
  refine ⟨hone L.output_centre L.gauge_centre L.input_centre L.frame_centre fun z hz ↦ hω ▸ ((hsrc L z).2 hz).2, fun y hy ↦ ?_⟩
  exact hone (L.output y hy) (L.gauge_eq _) (L.near y hy).self_of_nhds.2.1 (L.frame y hy) fun z hz ↦ hω ▸ ((hsrc L z).2 hz).1 y hy

/-- **The transformation of the second link in the components** (Core, `prop:second-configuration`, `eq:rotation-bound`): `k₂` differs from a transformation with values in `G` by a multiple of `Mς`, which is small against the room of the rotations at the sites of the reading set in the components. -/
theorem forSmall_outerGaugeRegion (B : OperationBase G) {κr : OperationConstants G B → ℝ} (hκr : ∀ K, 0 < κr K) : ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ ∀ L : S.SecondLink,
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ S.A.outerReadingSet, x ∈ S.ξ.region → G.NearGroup (L.k₂ (y * Complex.I) x)⁻¹ (κr K * S.siteRoom x) := by
  choose D hD hbd using fun K : OperationConstants G B ↦ Label.AreSmallOld.exists_secondOutput_bounds (G := G) (Cfl := K.m.Cfl) (Cl := K.m.Cl) (C₂₈ := K.m.C₂₈) (cg := K.m.cg) (F := K.ν.boundFactor B.L K.m.Cfl) K.hcol.nonneg K.hlink.nonneg K.hm.2.2 K.hm.1 (FlowNumbers.boundFactor_nonneg K.hcol.nonneg)
  obtain ⟨P, hP⟩ : ∃ P : OperationConstants G B → ℝ, ∀ K, P K = D K * ((B.L : ℝ) ^ K.e * K.Cς) + 1 := ⟨_, fun _ ↦ rfl⟩
  have hP₀ (K : OperationConstants G B) : 0 < P K := by
    rw [hP]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (zero_le_one.trans (hD K)) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) K.hCς)) one_pos
  refine ((forSmall_sizes B (δ := fun K ↦ 1 / (2 * P K)) fun K ↦ div_pos one_pos (mul_pos two_pos (hP₀ K))).and (forSmall_regionRoom B (τ := fun K ↦ κr K / (2 * P K)) fun K ↦ div_pos (hκr K) (mul_pos two_pos (hP₀ K)))).mono ?_
  intro K T f c ϖ a C n S ⟨⟨_, _, hsz⟩, hroom⟩ L y hy x hx hxr
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  obtain ⟨hD₁, hD₁₂, hD₂₃, -⟩ := hg.outerStageDomains (D := S.D) hst
  have hos : x ∈ S.outerSites := by
    have h : x ∈ S.A.Y₁ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport) := (mem_bondsIn.1 ((hg.outerStageMargins (D := S.D) hst x hx).1 0)).1
    rw [← hD₁] at h
    exact h
  have hxY : x ∈ S.setting₂.Y := Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨hD₁₂ (hD₁ ▸ (Finset.mem_inter.1 hos).1), Finset.mem_compl.1 (Finset.mem_inter.1 (Finset.mem_inter.1 hos).2).1⟩, (Finset.mem_inter.1 (Finset.mem_inter.1 hos).2).2⟩
  have hfar : ∀ w ∉ S.Y₂, 6 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n) + 3 * C.L ^ n < dinf x w := Label.TermPieceChain.outerStageBoundary (A := S.A) (D := S.D) (x := x) hst hx
  have hρn := (hsz n le_rfl).1
  obtain ⟨X, hX⟩ : ∃ X, X = K.Cς * S.Φ.ρ.ρ₀ n := ⟨_, rfl⟩
  have he₃ : 0 ≤ S.e₃ ∧ S.e₃ ≤ X := hX ▸ S.he₃
  have hςX : S.ς ≤ X := hX ▸ S.hς
  have hCM : (C.M : ℝ) = (B.L : ℝ) ^ K.e := by rw [← S.hCL, ← S.hCe]; exact_mod_cast rfl
  have hm : D K * (C.M * X) ≤ P K * S.Φ.ρ.ρ₀ n := by
    rw [hCM, hX, hP]
    have h : D K * ((B.L : ℝ) ^ K.e * (K.Cς * S.Φ.ρ.ρ₀ n)) = D K * ((B.L : ℝ) ^ K.e * K.Cς) * S.Φ.ρ.ρ₀ n := by ring
    rw [h, add_mul, one_mul]
    exact le_add_of_nonneg_right hρn.1.le
  have hm₁ : P K * S.Φ.ρ.ρ₀ n ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left hρn.2 (hP₀ K).le).trans_eq ?_
    field_simp [(hP₀ K).ne']
  have O := L.output y hy
  have I := (L.near y hy).self_of_nhds.2.1
  obtain ⟨m₃, m₂, h₃, h₃₀, h₂₀, h₂, hle⟩ := I.exists_le
  have h₀ := I.base_nonneg
  have ht := S.ht₀
  obtain ⟨-, hk, -⟩ := hbd K (by rw [S.hCL]) O (L.gauge_eq _) I.fluctuation_eq I.norm_second_gauge_le (fun x hx ↦ (h₃ x hx).trans (by linarith only [h₂₀, hle, ht, h₀, hςX])) (fun x hx ↦ (h₂ x hx).trans (by linarith only [h₃₀, hle, ht, h₀, hςX])) hD₂₃ K.hν.2.2.1 he₃.1 he₃.2
    (by linarith only [h₃₀, h₂₀, hle, ht, h₀]) hςX (hm.trans (hm₁.trans (by norm_num)))
  obtain ⟨w, -, hw, e⟩ := hk x hxY hfar
  obtain ⟨q, hq, hqG⟩ : ∃ q, q = S.A.h𝒳.secondReference S.A.𝔫.toBoundaryParams S.A.hL S.Y₃ L.h₀ L.v₀ (bc S.setting₂.D'.toDomSeq x) ∧ q ∈ G.carrier := ⟨_, rfl, O.source.reference_mem _⟩
  rw [← hq] at e
  have hwn := hw.trans hm
  have hwi := Units.norm_inv_sub_one_le_two_mul w hwn hm₁
  have hr : 2 * (P K * S.Φ.ρ.ρ₀ n) ≤ κr K * S.siteRoom x := by
    have h := mul_le_mul_of_nonneg_left (hroom x hx hxr) (mul_pos two_pos (hP₀ K)).le
    have h' : 2 * P K * (κr K / (2 * P K) * S.siteRoom x) = κr K * S.siteRoom x := by field_simp [(hP₀ K).ne']
    linarith only [h, h']
  refine ⟨q⁻¹, inv_mem hqG, ?_, ?_⟩
  · have e₁ : (L.k₂ (y * Complex.I) x)⁻¹ * q⁻¹⁻¹ = q⁻¹ * w⁻¹ * q⁻¹⁻¹ := by rw [e, mul_inv_rev]
    rw [e₁]
    exact (LatticePaths.norm_conj_sub_one' (h := w⁻¹) (G.unitary _ (inv_mem hqG))).trans_le (hwi.trans hr)
  · have e₁ : ((L.k₂ (y * Complex.I) x)⁻¹ * q⁻¹⁻¹)⁻¹ = q⁻¹ * w * q⁻¹⁻¹ := by rw [e]; group
    rw [e₁]
    exact (LatticePaths.norm_conj_sub_one' (h := w) (G.unitary _ (inv_mem hqG))).trans_le (hwn.trans (by linarith only [hr, mul_nonneg (hP₀ K).le hρn.1.le]))

end CoreLean.WilsonLoop
