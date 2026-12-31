module

public import CoreLean.WilsonLoop.Core.AveragesRegularData
public import CoreLean.WilsonLoop.Core.LayerCurrents
public import CoreLean.WilsonLoop.Core.MeanTransport
public import CoreLean.WilsonLoop.Core.MinimiserSetting
public import CoreLean.WilsonLoop.Core.MinimiserSmallness
public import CoreLean.WilsonLoop.Core.ReferenceField
public import CoreLean.WilsonLoop.Core.StepRemainder
public import CoreLean.WilsonLoop.Core.SupportComparisonCritical

/-!
# A critical field as its own base

Core, `lem:layer-base`(i) and (ii) at zero. The plaquette bounds through order `n`
suffice for the averages, the critical orbit of the shorter sequence and the
current of the zero form. The field need not be in the axial gauge.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceAverages SequenceOperators PairConcrete RetainedVariational
  BlockHolonomies SupportCont SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- The interior estimate of `lem:layer-gauge-condition` in the units of the
scales. A common upper bound for the plaquette constants suffices. -/
private theorem exists_layer_current_on_support (hG : G.LieInput) (hL : 3 ≤ L) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {S : Scales}, S.L = L →
      ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R},
      4 * S.L ≤ R * S.L ^ e →
      ∀ {W : Finset (Site S.size)} {α : ℕ → ℝ} {n : ℕ} {U : Config N S.size},
      IsLayerCritical hG D.toSeqDom α n (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
        (U.cast D.size_eq_N0) →
      ∀ {a : ℝ}, 0 ≤ a → a ≤ c → (∀ l ≤ n, α l ≤ a) →
      ∀ l ≤ n, ∀ μ x, x ∈ D.Ω l → (μ, x) ∈ innerBondsIn W →
        ‖current (S.spacing 0 : ℂ) hG U μ x‖ ≤ C * a / S.spacing l ^ 3 := by
  obtain ⟨c, C, hc, hC, hJ⟩ := exists_layer_current hG G.isClosed_mats L hL
  refine ⟨c, C, hc, hC, ?_⟩
  intro S hS e he R _ D hRM W α n U h a ha hac hα l hl μ x hx hb
  have h' : IsLayerCritical hG D.toSeqDom (fun _ ↦ a) n
      (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) (U.cast D.size_eq_N0) :=
    ⟨h.le, h.collar, h.real, fun i hi ↦ (h.plaq i hi).mono Set.Subset.rfl
      (mul_le_mul_of_nonneg_right (hα i hi) (sq_nonneg _)), h.crit⟩
  have hx' : x.cast D.size_eq_N0 ∈ D.toSeqDom.toDomSeq.Ω l := by
    rwa [D.mem_toSeqDom_toDomSeq_Ω, Site.cast_symm_cast]
  have hs := (six_plaqIn_image_cast D.size_eq_N0).2 (six_plaqIn_coe_iff.2 hb)
  have hi : RetainedSmallField.IsInteriorBond D.toSeqDom
      (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
      μ (x.cast D.size_eq_N0) :=
    ⟨(cast_mem_bondsOf_image_cast D.size_eq_N0).2
      (mem_bondsOf_coe_iff.2 (innerBondsIn_subset_bondsIn W hb)),
      fun ν hν ↦ ⟨(hs ν hν).1.swap, (hs ν hν).2.swap⟩⟩
  have H := (hJ D.toSeqDom hS hRM h' monotone_const ha l hl hac).2 μ _ hx' hi
  rw [aC, D.a0_toSeqDom, D.sp_toSeqDom, current_cast] at H
  exact (le_div_iff₀' (pow_pos (S.spacing_pos l) 3)).2 H

/-- **A critical field is a transform of the axial minimiser for its own averages**
(Core, `lem:layer-base`(i), `lem:two-minimisers`(i), `prop:comparison`(i),
`thm:minimiser`(ii)). The support is unchanged on truncation. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_axialMinimiser_of_isLayerCritical
    (hK : K.IsMinimalOrbit hr hG) (hL : 3 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
      {D : DomainSeq S e he R}, K.Fits D → ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}
      (T : D.Support K.eM₁ heM₁ K.R₂) {α : ℕ → ℝ} {n : ℕ} {U : GField G S.size},
      IsLayerCritical hG D.toSeqDom α n (Site.cast D.size_eq_N0 '' (T.sites : Set (Site S.size)))
        (U.toConfig.cast D.size_eq_N0) →
      ∀ {a : ℝ}, 0 ≤ a → a ≤ c → (∀ l ≤ n, α l ≤ a) →
      K.Fits (D.truncate n) ∧ (∃ T' : (D.truncate n).Support K.eM₁ heM₁ K.R₂, T'.sites = T.sites) ∧
      IsRegularData hr (D.truncate n) T.sites (Data.averages hr U) (2 * ((L : ℝ) ^ 2 * a)) ∧
      ∃ (F : GField G S.size) (u : Site S.size → G.carrier),
        restrict T.sites F = axialMinimiser hr (D.truncate n) T.sites hG
          (TransportRule.mean S hr hG) K.a₀v K.a₁v (Data.averages hr U) ∧
        EqOnBondsIn T.sites U.toConfig
          (F.toConfig.gauge fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) := by
  obtain ⟨c, C, hc, -, hJ⟩ := exists_layer_current_on_support hG hL
  have hC' : 0 < max 1 C := lt_max_of_lt_left one_pos
  have hL' : 0 < 2 * (L : ℝ) ^ 2 := by positivity
  refine ⟨min c (min (K.a₀v / max 1 C) (K.a₁v / (2 * (L : ℝ) ^ 2))),
    lt_min hc (lt_min (div_pos K.a₀v_pos hC') (div_pos K.a₁v_pos hL')), ?_⟩
  intro S e he R _ D hD heM₁ T α n U h a ha hac hα
  obtain ⟨hac, ha₀, ha₁⟩ := (le_min_iff.trans (and_congr_right' le_min_iff)).mp hac
  have hCa := (le_div_iff₀' hC').1 ha₀
  have ha₀ := (le_mul_of_one_le_left ha (le_max_left 1 C)).trans hCa
  have hε : 2 * ((L : ℝ) ^ 2 * a) ≤ K.a₁v := by
    rw [← mul_assoc]
    exact (le_div_iff₀' hL').1 ha₁
  have hfit : K.Fits (D.truncate n) := hD.truncate n
  let T' : (D.truncate n).Support K.eM₁ heM₁ K.R₂ :=
    ⟨T.sites, T.isUnion, fun x y hy ↦ T.mem_of_dinf_le x y (D.truncate_Ω_subset n 1 hy)⟩
  have hcol := T'.hasCollar hfit.two_le_R₂_mul
  -- The longer sequence supplies exactly the plaquettes of the nonempty domains.
  have hp (l : ℕ) (x : Site S.size) (μ ν : Fin 4)
      (hx : plaqCorners x μ ν ⊆ T.sites ∩ (D.truncate n).Ω l) :
      (plaqDev U (x, μ, ν) : ℝ) ≤ a * (S.spacing 0 / S.spacing l) ^ 2 := by
    have hl : l ≤ n := by
      have hx' := (mem_inter.mp ((plaqCorners_subset_iff.mp hx).1)).2
      by_contra! hlt
      rw [DomainSeq.truncate_Ω_of_lt hlt] at hx'
      exact notMem_empty _ hx'
    rw [DomainSeq.truncate_Ω_of_le hl] at hx
    have H := h.plaq l hl
    rw [D.image_cast_inter_toDomSeq_Ω, BlockHolonomies.plaqBoundHS_cast_iff,
      D.a0_toSeqDom, D.sp_toSeqDom, plaqBoundHS_toConfig_iff_forall_plaqCorners_subset] at H
    exact (H x μ ν hx).trans (mul_le_mul_of_nonneg_right (hα l hl) (sq_nonneg _))
  have hreg : IsRegularData hr (D.truncate n) T.sites (Data.averages hr U)
      (2 * ((L : ℝ) ^ 2 * a)) := by
    have hsmall : (S.L : ℝ) ^ 2 * a ≤ regAvgSmallConst G r S.L := by
      rw [hD.L_eq]
      exact K.le_regAvgSmallConst_of_two_mul_le hε
    simpa only [hD.L_eq] using isRegularData_averages hr _ hD.two_mul_L_le hcol ha
      hsmall (U := U) (fun l _ ↦ hp l)
  refine ⟨hfit, ⟨T', rfl⟩, hreg, ?_⟩
  have hU : restrict T.sites U ∈ regularFields (D.truncate n) T.sites hG K.a₀v := by
    refine (restrict_mem_regularFields_iff U).2 ⟨fun l _ p hp' ↦ ?_, fun l _ b hb hb' ↦ ?_⟩
    · exact (hp l p.1 p.2.1 p.2.2 (mem_plaquettesIn.mp hp').2).trans
        (mul_le_mul_of_nonneg_right ha₀ (sq_nonneg _))
    · have hx := (mem_bondsIn.mp hb').1
      have hl : l ≤ n := by
        by_contra! hlt
        rw [DomainSeq.truncate_Ω_of_lt hlt] at hx
        exact notMem_empty _ hx
      rw [DomainSeq.truncate_Ω_of_le hl] at hx
      exact (hJ hD.L_eq hD.four_mul_L_le h ha hac hα l hl _ _ hx hb).trans
        (div_le_div_of_nonneg_right
          ((mul_le_mul_of_nonneg_right (le_max_right 1 C) ha).trans hCa)
          (pow_pos (S.spacing_pos l) 3).le)
  -- Comparison of the kernels also covers the sequence of order zero.
  have hcrit : IsCritical hr (D.truncate n) T.sites hG K.a₀v (Data.averages hr U)
      (restrict T.sites U) := by
    refine ⟨⟨hU, restrict_mem_fieldsWithData_averages hr _ _ U⟩, ?_⟩
    rw [toSupported_restrict]
    exact retained_comparison_restrict_critical D.toSeqDom (D.truncate n).toSeqDom hG
      rfl rfl rfl _ _ _ h.collar (DomainSeq.supportCollar_iff.2 hcol)
      hD.two_mul_L_le hD.two_mul_L_le
      (fun j _ hx ↦ Scales.toTorus_mono (D.truncate_Ω_subset n j) hx) h.crit
  have H := (hK.minimiserHyp hfit T').toMinimiserUniquenessHyp
  have hmin := H.isMinimal_axialMinimiser (TransportRule.mean S hr hG) (hreg.mono hε)
  obtain ⟨u, hu⟩ := (H.minimalOrbit.isCritical_iff_mem_orbit (by positivity) hε hreg hmin _).1 hcrit
  let A := axialMinimiser hr (D.truncate n) T.sites hG (TransportRule.mean S hr hG)
    K.a₀v K.a₁v (Data.averages hr U)
  refine ⟨A.extend 1, u.val, restrict_extend _ _, fun b hb ↦ ?_⟩
  have heq : u.val • restrict T.sites (A.extend 1) = restrict T.sites U := by
    rw [restrict_extend]
    exact hu
  exact congrArg Subtype.val (congrFun heq ⟨b, hb⟩).symm

/-- **The zero form represents the critical field over itself** (Core, `lem:layer-base`(ii)
at zero). The unit cube in the localised setting contains the six plaquettes of
each outgoing bond. -/
theorem exists_isBaseRep_of_isLayerCritical (hG : G.LieInput) (hL : 3 ≤ L) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {S : Scales}, S.L = L →
      ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R},
      4 * S.L ≤ R * S.L ^ e →
      ∀ {W : Finset (Site S.size)} {α : ℕ → ℝ} {n : ℕ} {U : Config N S.size},
      IsLayerCritical hG D.toSeqDom α n (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
        (U.cast D.size_eq_N0) →
      ∀ {a : ℝ}, 0 ≤ a → a ≤ c → (∀ l ≤ n, α l ≤ a) →
      ∀ {f f' P P' : ℕ} {hf : f ≤ S.mT} {hf' : f' ≤ S.mT} (𝔖 : LocalisedSetting hf P hf' P'),
      𝔖.X ⊆ W → (∀ x ∈ 𝔖.Y, 𝔖.D.toDomSeq.sc x ≤ n ∧ x ∈ D.Ω (𝔖.D.toDomSeq.sc x)) →
      ∀ βd : ℝ, IsBaseRep 𝔖 hG βd (C * a) U 0 U := by
  obtain ⟨c, C, hc, hC, hJ⟩ := exists_layer_current_on_support hG hL
  refine ⟨c, C, hc, hC, ?_⟩
  intro S hS e he R _ D hRM W α n U h a ha hac hα f f' P P' hf hf' 𝔖 hX hY βd
  refine IsBaseRep.zero (mul_nonneg hC ha) fun x hx ↦ ?_
  have hp := 𝔖.D'.spacingAt_pos x
  rw [← le_div_iff₀' (by positivity)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦ ?_
  have hb := innerBondsIn_mono ((𝔖.unitCube_subset x hx).trans hX)
    (DomainSeq.mem_innerBondsIn_unitCube μ)
  exact (hJ hS hRM h ha hac hα _ (hY x hx).1 μ x (hY x hx).2 hb).trans
    (div_le_div_of_nonneg_left (mul_nonneg hC ha) (pow_pos hp 3)
      (pow_le_pow_left₀ hp.le (𝔖.spacingAt_le x) 3))

end CoreLean.WilsonLoop

end
