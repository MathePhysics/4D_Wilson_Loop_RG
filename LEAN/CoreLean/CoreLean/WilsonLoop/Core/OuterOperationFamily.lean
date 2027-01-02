module

public import CoreLean.WilsonLoop.Core.OuterFamilyNear
public import CoreLean.WilsonLoop.Core.OperationLinkData
public import CoreLean.WilsonLoop.Core.OuterOperationBase
public import CoreLean.WilsonLoop.Core.OuterOperationCall
public import CoreLean.WilsonLoop.Core.OuterOperationCollars
public import CoreLean.WilsonLoop.Core.OuterOperationForm
public import CoreLean.WilsonLoop.Core.OuterOperationMargins
public import CoreLean.WilsonLoop.Core.OuterOperationRead
public import CoreLean.WilsonLoop.Core.OuterOperationSecond
public import CoreLean.WilsonLoop.Core.OuterOperationThresholds
public import CoreLean.WilsonLoop.Core.ZoneReadSegment

/-!
# The outer family of an operation

Core, `prop:third-pair`(iii), (iv), `prop:chain-excess`, `prop:chain-membership`(iii).

* `forSmall_outerFamily`: for small couplings the third configuration along the points of the chain of an operation is, outside the old region, a family over the gauge field of the argument with half of the room, and the real centre is a small move of this field.
-/

@[expose] public section

open Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages RetainedVariational ParamExp Transports SmallFieldBlocks AverageHolo OperationFamily

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

omit [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- **The form of a pair in the unit of a neighbouring layer**: within the distance `L^i` of a site of the layer `i` the layers are at least `i - 1`, so the bounds in the units of the layers give one in the unit `a_i`. -/
theorem ExplicitConditions.unitNorm_le_of_d1_le {C : CubeSystem} {n R : ℕ} [NeZero R] {ℓ : Label C n} (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R) (hM : 1 ≤ C.eM) {Ω : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))} {X : Finset (Site C.size)}
    {βd CJ : ℝ} {d ρ₀ ρ₁ : ℕ → ℝ} {Ub : Config N (SequenceAverages.N0 D₀.toSeqDom)} {V : Config N C.size} {J p : Form1 N (SequenceAverages.N0 D₀.toSeqDom)} {A : Form1 N C.size} {K : Form2 N (SequenceAverages.N0 D₀.toSeqDom)}
    {ψ : Form0 N (SequenceAverages.N0 D₀.toSeqDom)} (h : ExplicitConditions D₀.toSeqDom G βd Ω n (C.toScales.toTorus X) d ρ₀ ρ₁ CJ Ub J (V.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 A) K ψ p)
    (hΩ : ∀ i, Ω i = C.toScales.toTorus (ℓ.Ω i)) (hs : ∀ m ≤ n, (C.L : ℝ) ^ 2 * (d m * ρ₁ m) ≤ 1 / 512) {x x' : Site C.size} {i : ℕ} (hi : InLayer D₀.toSeqDom Ω n i (x.cast D₀.size_eq_N0)) (hd : d1 x x' ≤ C.L ^ i)
    (hc : ∀ κ l, plaqCorners x' κ l ⊆ X) : unitNorm V A (C.spacing i) x' ≤ 1 / 256 := by
  have hΩ₀ : Ω 0 = Set.univ := by
    rw [hΩ, show ℓ.Ω 0 = Finset.univ from ℓ.toDomainSeq.Ω_zero]
    exact C.toScales.toTorus_univ
  obtain ⟨m, hm, hmax⟩ := exists_inLayer (S := D₀.toSeqDom) hΩ₀ n (Site.cast D₀.size_eq_N0 x')
  have him : i ≤ m + 1 := by
    rcases i with - | k
    · exact Nat.zero_le _
    have h₁ : x ∈ ℓ.Ω (k + 1) := by
      have h := hi.mem
      rw [hΩ] at h
      exact D₀.ef_cast_mem_toTorus_iff.1 h
    have h₂ : C.L ^ (k + 1) ≤ 27 * C.M * C.L ^ k := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (C.L_le_M.trans (Nat.le_mul_of_pos_left _ (by norm_num)))
    have h₃ : x' ∈ ℓ.Ω k := ℓ.mem_Ω_of_dinf_le hi.le h₁ (((dinf_comm _ _).trans_le (dinf_le_d1 x x')).trans (hd.trans h₂))
    refine Nat.succ_le_succ (hmax k ((Nat.le_succ k).trans hi.le) ?_)
    rw [hΩ]
    exact D₀.ef_cast_mem_toTorus_iff.2 h₃
  have hsp : C.spacing i ≤ C.L * C.spacing m := (C.toScales.spacing_monotone him).trans_eq (C.toScales.spacing_succ m)
  have hL₁ : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hX := D₀.ef_preimage_toTorus X
  refine (unitNorm_le_add (p := 1 / 512) (q := 1 / 512) (C.spacing_pos i).le (by norm_num) (by norm_num) (fun μ ↦ ?_) ?_).trans (by norm_num)
  · have hB := plaqCorners_subset_iff.1 (hc μ μ)
    have hv := h.form_sup m _ hm μ ((cast_mem_bondsOf_fineSet_iff hX).2 (mem_bondsIn.2 ⟨hB.1, hB.2.1⟩))
    rw [D₀.sp_toSeqDom, Form1.cast_apply_cast] at hv
    have h₁ : C.spacing i * ‖A μ x'‖ ≤ C.L * (C.spacing m * ‖A μ x'‖) := (mul_le_mul_of_nonneg_right hsp (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
    have h₂ : (C.L : ℝ) * (C.spacing m * ‖A μ x'‖) ≤ C.L ^ 2 * (d m * ρ₁ m) := mul_le_mul (le_self_pow₀ hL₁ two_ne_zero) hv (mul_nonneg (C.spacing_pos m).le (norm_nonneg _)) (sq_nonneg _)
    exact h₁.trans (h₂.trans (hs m hm.le))
  · rintro ⟨μ, ν⟩
    have hv := h.form_grad m _ hm μ ν ((plaqIn_fineSet_cast_iff hX).2 (hc μ ν))
    rw [D₀.sp_toSeqDom, D₀.aC_toSeqDom, gradU, Dfw_cast] at hv
    have h₁ : C.spacing i ^ 2 ≤ (C.L * C.spacing m) ^ 2 := pow_le_pow_left₀ (C.spacing_pos i).le hsp 2
    rw [mul_pow] at h₁
    exact ((mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans_eq (mul_assoc _ _ _)).trans ((mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans (hs m hm.le))

/-- **The family over the gauge field of the argument, and the comparison of the real centre with it** (Core, `prop:third-pair`(iii), (iv), `prop:chain-excess`, `prop:chain-membership`(iii)). Outside the old region the third
configuration is `W^u`, where `W`, `F` satisfy the explicit conditions with the radii `ρ.narrow (1/2)`, with the factor `1/8` in the shells `T₂`, and with bounds in the unit `a_h` around the transition `T'`. The real centre is
`(e^{ia₀𝔥}U)^g` with a small real form `𝔥`. The gauge factors `u`, `g` are close to one real transformation `v`, and `gu⁻¹` is close to the gauge of the argument. -/
theorem forSmall_outerFamily (B : OperationBase G) {κ κr : OperationConstants G B → ℝ} (hκ : ∀ K, 0 < κ K) (hκb : OperationConstants.IsBoundaryFree κ) (hκr : ∀ K, 0 < κr K) (hκrb : OperationConstants.IsBoundaryFree κr) : ∃ ϑc : OperationConstants G B → ℝ, (∀ K, 0 < ϑc K) ∧ ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ S.HasFirstCentre S.D (ϑc K) → S.HasCentreComponents → S.HasThirdField →
    ∀ (Ω : ℕ → Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT))) (T₁ T₂ T' : Finset (Site C.size)), (∀ i, Ω i = C.toScales.toTorus (S.ℓ.Ω i)) →
      T₁ ⊆ S.A.outerReadingSet → T₂ ⊆ S.A.outerReadingSet → T' ⊆ S.A.outerReadingSet →
      (∀ x ∈ T₁, x ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω S.n → x ∈ S.ℓ.Ω (S.n - 2)) →
      (∀ x ∈ T₂, x ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω S.n ∧ x ∉ S.ℓ.Ω S.n) →
      (∀ x ∈ T', x ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω S.n ∧ (S.A.h𝒳.commonSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.A.Y₁).toDomSeq.sc x = S.old ∧ x ∈ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (9 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old)) →
    ∀ (TT TS TN : Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT))), TT = C.toScales.toTorus S.A.outerReadingSet → TS = C.toScales.toTorus T₂ → TN = C.toScales.toTorus T' →
    ∃ (W : ℂ → Config N (SequenceAverages.N0 S.Φ.D₀.toSeqDom)) (F : ℂ → BaseForms N S.Φ.D₀.toSeqDom) (u k₂ : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (g v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
      (𝔥 : Form1 N C.size) (p : Site C.size → ℝ) (m l m₂ l₂ : ℕ → ℝ) (r₀ r₁ v₀ m' l' : ℝ),
      let ρ := S.radii
      let q := S.small (κ K)
      let d := fun x ↦ if x ∈ T' then q else κ K
      let 𝔢 := fun x : Site C.size ↦ S.Φ.D₀.toSeqDom.ef (x.cast S.Φ.D₀.size_eq_N0)
      let InL := fun (x : Site C.size) (i : ℕ) ↦ InLayer S.Φ.D₀.toSeqDom Ω S.n i (x.cast S.Φ.D₀.size_eq_N0)
      let Ex := fun (Ω' : ℕ → Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT))) (j : ℕ) (X : Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT))) (c s₀ s₁ : ℕ → ℝ) (z : ℂ) ↦
        ExplicitConditions S.Φ.D₀.toSeqDom G S.Φ.Q₀.βd Ω' j X c s₀ s₁ ρ.CJ (W z) (current (aC S.Φ.D₀.toSeqDom) S.Φ.c.hG (W z)) (S.field.cast S.Φ.D₀.size_eq_N0) (F z).A (F z).K (F z).ψ (F z).p
      -- the family
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, (∀ μ x, AnalyticAt ℂ (fun z ↦ (W z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧ FormsAnalyticAt (S := S.Φ.D₀.toSeqDom) TT F (y * Complex.I) ∧
        ∀ x ∈ S.A.outerReadingSet, AnalyticAt ℂ (fun z ↦ (u z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
      (∀ᶠ x : ℝ in 𝓝 0, (∀ μ b, W x μ b ∈ G.carrier) ∧ FormsReal (S := S.Φ.D₀.toSeqDom) G TT (F x) ∧ ∀ b ∈ S.A.outerReadingSet, u x b ∈ G.carrier) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, EqOnBondsIn S.A.outerReadingSet (S.config (y * Complex.I)) (((W (y * Complex.I)).cast S.Φ.D₀.size_eq_N0.symm).gauge (u (y * Complex.I))) ∧
        Ex Ω S.n TT ((ρ.narrow (1 / 2)).factor .large S.n) (ρ.narrow (1 / 2)).ρ₀ (ρ.narrow (1 / 2)).ρ₁ (y * Complex.I) ∧ Ex Ω S.n TS (fun _ ↦ 1 / 8) ρ.ρ₀ ρ.ρ₁ (y * Complex.I) ∧
        Ex (fun _ ↦ Set.univ) S.old TN (fun _ ↦ 1) (fun _ ↦ r₀) (fun _ ↦ r₁) (y * Complex.I) ∧
        HasHolderBound S.Φ.D₀.toSeqDom S.βm Ω S.n TT (fun i ↦ (ρ.narrow (1 / 2)).factor .large S.n i * (ρ.narrow (1 / 2)).ρ₁ i) (S.field.cast S.Φ.D₀.size_eq_N0) (F (y * Complex.I)).A ∧
        HasHolderBound S.Φ.D₀.toSeqDom S.βm Ω S.n TS (fun i ↦ 1 / 8 * ρ.ρ₁ i) (S.field.cast S.Φ.D₀.size_eq_N0) (F (y * Complex.I)).A ∧
        HasHolderBound S.Φ.D₀.toSeqDom S.βm (fun _ ↦ Set.univ) S.old TN (fun _ ↦ v₀) (S.field.cast S.Φ.D₀.size_eq_N0) (F (y * Complex.I)).A ∧
        ∀ x ∈ S.A.outerReadingSet, ∀ i, InL x i → ∀ x', d1 x x' ≤ C.L ^ i → (∀ κ l, plaqCorners x' κ l ⊆ S.A.outerReadingSet) →
          unitNorm S.field (Form1.cast S.Φ.D₀.size_eq_N0.symm (F (y * Complex.I)).A) (C.spacing i) x' ≤ 1 / 128) ∧
      -- the real centre over the gauge field of the argument
      (LatticeKappa.IsGField G S.field ∧ LatticeKappa.IsGField G S.link.field.toConfig ∧ (∀ x, g x ∈ G.carrier) ∧ (∀ b ∈ bondsIn S.A.outerReadingSet, 𝔥 b.1 b.2 ∈ G.lie) ∧
        EqOnBondsIn S.A.outerReadingSet (S.link.field.toConfig.gauge g⁻¹) (expMul (C.spacing 0 : ℂ) 𝔥 S.field) ∧ ∀ x ∈ S.A.outerReadingSet, unitNorm S.field 𝔥 (S.common.spacingAt x) x ≤ p x) ∧
      (CentreOuterNumbers ρ (1 / 2) S.n m l (zoneReserve ρ S.n) ∧ CentreShellNumbers ρ S.n m₂ l₂) ∧
      (∀ x ∈ S.A.outerReadingSet, ∀ i, InL x i → i ≤ S.common.toDomSeq.sc x ∧ ∀ y ∈ S.A.outerReadingSet, dist (𝔢 x) (𝔢 y) ≤ C.spacing i → C.spacing i / S.common.spacingAt y * p y ≤ 1 / 1024) ∧
      (∀ x ∈ T₁, ∀ i, InL x i → IsLinkBound S.field (C.spacing i) i S.βm x 𝔥 (l i) ∧ ∀ y ∈ T₁, dist (𝔢 x) (𝔢 y) ≤ C.spacing i → C.spacing i / S.common.spacingAt y * p y ≤ m i) ∧
      (∀ x ∈ T₂, ∀ i, InL x i → IsLinkBound S.field (C.spacing i) i S.βm x 𝔥 (l₂ i) ∧ ∀ y ∈ T₂, dist (𝔢 x) (𝔢 y) ≤ C.spacing i → C.spacing i / S.common.spacingAt y * p y ≤ m₂ i) ∧
      (∀ x ∈ T', S.old ≤ S.common.toDomSeq.sc x ∧ IsLinkBound S.field (C.spacing S.old) S.old S.βm x 𝔥 l' ∧
        ∀ y ∈ T', dist (𝔢 x) (𝔢 y) ≤ C.spacing S.old → C.spacing S.old / S.common.spacingAt y * p y ≤ m') ∧
      (0 ≤ v₀ ∧ l' < 1 / 256 ∧ m' ∈ Set.Icc 0 (1 / 1024) ∧ r₀ + 10 * m' ≤ q ∧ r₁ + 10 * m' ≤ q ∧ Real.sqrt N * r₀ ≤ 1 / 512 ∧ r₁ ≤ 1 / 64 ∧ v₀ + 600 * l' * (1 + 20 * v₀) ≤ q) ∧
      -- the gauge factors
      (∀ x ∈ S.A.outerReadingSet, ∃ b ∈ G.complexified, ∃ e ∈ G.lieC, ‖(b : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ d x ∧ ‖e‖ ≤ d x ∧ g x = b * expU (Complex.I • e) * v x) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ S.A.outerReadingSet, (∃ b ∈ G.complexified, ‖(b : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ d x ∧ u (y * Complex.I) x = b * k₂ (y * Complex.I) x) ∧
        ∃ e ∈ G.lieC, ‖e‖ ≤ d x ∧ k₂ (y * Complex.I) x = expU (Complex.I • e) * v x) ∧
      ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ S.A.outerReadingSet, S.IsNearSite (κr K) (y * Complex.I) x (g x * (u (y * Complex.I) x)⁻¹) := by
  obtain ⟨δ, C₀, Cm, Cd, A₀, c₀, ϱ, rF, Am, Bm, Kg, hδ, hC₀, hCm, hCd, hA₀, hc₀, hrF, hAm, hBm, hKg, H⟩ := MinimiserConstants.IsMinimalOrbit.exists_outerFamilyOn (hr := B.hr) (hG := B.hG) (Kd := B.Kd) B.hKₘ B.moved B.hL
  obtain ⟨Q, hQ⟩ : ∃ Q : OuterConstants, Q = ⟨δ, C₀, Cm, Cd, A₀, c₀, ϱ, rF, Am, Bm, Kg, hδ, hC₀, hCm, hCd, hA₀, hc₀, hrF, hAm, hBm, hKg⟩ := ⟨_, rfl⟩
  obtain ⟨ϑ, hϑ, hnum⟩ := forSmall_outerNumbers B Q
  obtain ⟨κg, hκg⟩ : ∃ κg : OperationConstants G B → ℝ, ∀ K, κg K = min (min (κ K) 1 / 200) (min (κr K) 1 / 2 ^ 13) := ⟨_, fun _ ↦ rfl⟩
  have hκgb : OperationConstants.IsBoundaryFree κg := fun K ↦ by rw [hκg, hκg, hκb K, hκrb K]
  have hκg₀ (K : OperationConstants G B) : 0 < κg K := by
    rw [hκg]
    exact lt_min (div_pos (lt_min (hκ K) one_pos) (by norm_num)) (div_pos (lt_min (hκr K) one_pos) (by norm_num))
  obtain ⟨ϑ₁, hϑ₁, hcentres⟩ := forSmall_outerCentres B hϑ
  obtain ⟨ϑ₂, hϑ₂, hform⟩ := forSmall_outerCentreForm B hκ (fun K ↦ ⟨hκg₀ K, by linarith only [(hκg K).trans_le (min_le_left _ _), min_le_left (κ K) 1, hκ K]⟩) hκgb hκg₀ hκgb
  refine ⟨fun K ↦ min (ϑ₁ K) (ϑ₂ K), fun K ↦ lt_min (hϑ₁ K) (hϑ₂ K), ((((hnum.and (hcentres.and (forSmall_outerCharts B Q hϑ))).and ((forSmall_outerRows B Q hϑ hκg₀ hκgb).and (forSmall_outerArgument B))).and
    ((forSmall_outerGauge B hκ hκg₀ hκgb).and hform)).and (forSmall_linkData B)).mono ?_⟩
  intro K T f c ϖ a C n S ⟨⟨⟨⟨hnum, hcen, hcha⟩, hrow, harg⟩, hgau, hfor⟩, hdat⟩ hfirst hcomp hthird Ω T₁ T₂ T' hΩ hT₁ hT₂ hT' hfar hsh hne TT TS TN hTT hTS hTN
  have hdat := hdat hthird
  have hN : 4 * S.Φ.D₀.toSeqDom.L ^ S.n < SequenceAverages.N0 S.Φ.D₀.toSeqDom := hdat.2.2.1
  obtain ⟨L⟩ := hthird.nonempty_thirdLink
  obtain ⟨V', V₀, Z₀, h', u', q', B₃, hq', cV₁, cZ₁, cV₂, cZ₂, cV', cV₀, cη₁, cη₂, cref, cZ₀, cuni, ccol, cax, crc, cag, cch, cav, cU, cqu⟩ := hcen (hfirst.mono (min_le_left _ _)) L
  obtain ⟨U₀, Bf, fm₁, fm₂, fa, fr, fmv, fch⟩ := hcha L Ω hΩ (C.toScales.toTorus S.pairSites₂) rfl
  obtain ⟨κ₀, κx, σ, ϱd, s, ηg, rη, rηb, rη', rκ₀, rex, rκ, rdom, rσs, rσm, rκX, rϱ, rκs, rκs', r𝔄, rσ, rX, rlay, rsrc, rκt, rnear⟩ := hrow L
  obtain ⟨P₀, hP₀, aex, aho, aan, are, afm⟩ := harg L.toSecondLink (C.toScales.toTorus S.pairSites₂) rfl
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅, n₁₆, n₁₇, n₁₈, n₁₉, n₂₀, n₂₁⟩ := hnum
  have hst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  subst hQ
  have hβ₀ : 0 < S.Φ.ρ.β := by
    rw [S.hρ]
    change (0 : ℝ) < 1 / 8
    norm_num
  have hv : S.radii.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid.narrow hβ₀ (by norm_num) (by norm_num)
  have hv₂ : S.outerRadii.IsValid N S.Φ.D₀.toSeqDom.L := hv.outer hβ₀ S.n
  have h0 (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : (S.v (y * Complex.I)).f = (S.v Complex.I).f := (S.hv.fields _).1
  have hβd : 0 < K.ν.βd ∧ K.ν.βd < 1 := K.hν.2.2.2.2 ▸ B.hβd
  obtain ⟨hD₁, hD₁₂, hD₂₃, hD₃, -, -, -⟩ := hg.outerStageDomains (D := S.D) hst
  have hmar := hg.outerStageMargins (D := S.D) hst
  obtain ⟨hdom, he₁, hgr⟩ := hg.outerStageCollars S.hY₁ (D := S.D) hst
  have hout₁ : S.A.outerReadingSet ⊆ S.A.Y₁ := fun x hx ↦ (Finset.mem_inter.1 (mem_bondsIn.1 ((hmar x hx).1 0)).1).1
  have hT : S.outerSites ⊆ S.setting₂.Y := fun x hx ↦ Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨hD₁₂ (hD₁ ▸ (Finset.mem_inter.1 hx).1), Finset.mem_compl.1 (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).1⟩, (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).2⟩
  have hos : S.A.outerReadingSet ⊆ S.outerSites := fun x hx ↦ by
    have h : x ∈ S.A.Y₁ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport) := (mem_bondsIn.1 ((hmar x hx).1 0)).1
    rw [← hD₁] at h
    exact h
  have hu : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
    rw [S.h𝔫]
    exact S.hmin.usesMinimiserConstants B.hr B.hG
  have hoX : S.A.outerReadingSet ⊆ S.setting₂.X := fun x hx ↦ S.setting₂.Y_subset_X (hT (hos hx))
  have hoX₂ : S.A.outerReadingSet ⊆ S.pairSites₂ := fun x hx ↦ Finset.mem_inter.2 ⟨hoX hx, (TermPieceChain.mem_readingNbhd.1 (Finset.mem_sdiff.1 hx).1).2⟩
  have hρ₁₀ : 0 ≤ S.radii.ρ₁ S.old := hv.ρ₁_nonneg S.old
  have hsmall_le (s t : ℝ) (h : s ≤ t) : S.small s ≤ S.small t := mul_le_mul_of_nonneg_right h hρ₁₀
  have hsmall₀ (s : ℝ) (h : 0 < s) : 0 < S.small s := by
    have h' : 0 < 1 * S.radii.ρ₁ S.old := n₂₁
    exact mul_pos h (by linarith only [h'])
  have hκg₁ : κg K ≤ 1 := by
    linarith only [(hκg K).trans_le (min_le_left _ _), min_le_right (κ K) 1]
  have hκg₂ : 200 * κg K ≤ κ K := by
    linarith only [(hκg K).trans_le (min_le_left _ _), min_le_left (κ K) 1]
  have hkd : K.nb.Kd = B.Kd := K.hKd
  have hrad (t : ℝ) : ϑ K ≤ outerBaseRadius B.L t (ϑ K) K.m.Cfl K.m.cg Kg := (le_max_right _ _).trans (le_max_left _ _)
  have chart {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} {U : GField G C.size} {q : Site C.size → G.carrier} {W : Config N C.size} {t t' : ℝ} (htt : t ≤ t') (h : IsBaseStepChart (S := C.toScales) hi b U q W t) :
      IsBaseStepChart (S := C.toScales) hi b U q W t' := by
    obtain ⟨F, k, h₁, h₂, h₃⟩ := h
    exact ⟨F, k, h₁, fun d hd ↦ ⟨(h₂ d hd).1, (h₂ d hd).2.trans htt⟩, fun y hy ↦ by
      obtain ⟨l, hl, hl', e⟩ := h₃ y hy
      exact ⟨l, hl, hl'.trans htt, e⟩⟩
  have call := H (eMc := K.eMc) n₁ n₂ (C' := C) S.A.hL (𝔫 := S.A.𝔫) ?hset (n := S.n) (ℓ := S.ℓ) (P := S.ops) (𝒳 := S.ξ.treated) S.A.h𝒳 (Y₁ := S.D.Y₁) (Y₂ := S.Y₂) (Y₃ := S.Y₃)
    ?gY₁ ?gU ?gX ?gY₂ ?gsub (Z := S.centre) (ε := K.nb.ε) K.hε.1 n₄ cV₁ ?cZ₁ cV₂ ?cZ₂ (V' := V') cV' (η := ϑ K) (η' := ϑ K) (hϑ K) (hϑ K).le n₅ n₆ cη₁ cη₂ (A := S.args) fm₁ fm₂ fa fr (U₀ := U₀) (B := Bf) (k₂ := L.k₂) fmv
    (κ₀ := κ₀) (fun i hi b hb ↦ (rκ₀ i hi b hb).1) (ηg := ηg) ?hηg ?hηg' rηb rex (κ := κx) rκ rdom (𝔖 := S.setting₂) (ν := K.ν) (Cfl := K.m.Cfl) (cg := K.m.cg) (t₀ := S.t₀) (τ₀ := S.τ₀) (Cβ := K.m.Cβ) (V := S.base₂) (Zr := L.Zr) (σ := σ) (ϱd := ϱd) (s := s) (X := S.A.outerReadingSet)
    ?e₁ n₁₅ ?e₃ K.hν.2.2.1 K.hcol.nonneg K.hm.2.1 ?e₇ ?e₈ ?e₉ ?e₁₀ ?e₁₁ rσs rσm n₁₇ rκX rϱ rκs rκs' (I := L.flow) (𝔶 := L.y₂) (𝔄 := L.𝔄) (gf := L.g₂) ?f₁ ?f₂ ?f₃ r𝔄 rσ ?f₆ ?f₇
    (R₀ := S.Φ.R₁) S.Φ.D₀ (ρ := S.outerRadii) (Ω := S.p.Ω) (Ω' := Ω) (Y := C.toScales.toTorus S.pairSites₂) (Y' := C.toScales.toTorus S.A.outerReadingSet) (Λ := S.ℓ.Ω) ?l₁ ?l₂ ?l₃ ?l₄ hΩ rfl ?l₅
    (A' := fun z ↦ Form1.cast S.Φ.D₀.size_eq_N0.symm (S.Fz z).A) (P₀ := P₀) ?l₆ aex aho aan are n₃ ?m₂ ?m₃ n₁₈ n₁₂ rX rlay
    (V₀ := V₀) (Z₀ := Z₀) (h := h') (u := u') (q := q') (α := ϑ K) (s₀ := ϑ K) (B₃ := B₃) (ϱ' := K.nb.ϱ) cV₀ ?c₁ ?c₂ le_rfl (hϑ K).le n₇ n₈ n₉ cuni ccol ?c₁₀ ?c₁₁ n₁₆ cax ?c₁₄ ?c₁₅ ?c₁₆ n₁₃ K.hm.1 n₁₀ n₁₄ afm rsrc
    cag ?a₂ ?a₃ cav cU cqu rκt ?a₈
  case hset => exact { hu with isMinimalOrbit := B.hKₘ, R₂_mul_M₁_le := by rw [S.hCL]; exact (Nat.le_mul_of_pos_left _ (show 0 < B.L from (by norm_num : 0 < 28).trans_le B.hL)).trans (by rw [← mul_assoc]; exact n₁), eMc_le_eM₂ := S.heMc }
  case gY₁ => rw [hD₁]; exact ⟨he₁, hgr⟩
  case gU => rw [hD₁]; exact hg.cells
  case gX => rw [hD₁]; exact hg.outerPieceSaturated
  case gsub => rw [hD₁]; exact hD₁₂
  case cZ₁ => exact hkd ▸ cZ₁
  case cZ₂ => exact hkd ▸ cZ₂
  case c₁ => exact hkd ▸ cZ₀
  case hηg => exact fun x ↦ (rη x).1
  case hηg' => exact fun x ↦ (rη x).2.trans (min_le_left _ _)
  case e₃ => exact cref
  case e₇ => exact hβd.1
  case e₈ => exact hβd.2
  case e₉ => rw [hD₁]; exact fun x hx ↦ (hmar x hx).1
  case e₁₀ => exact fun x hx ↦ (hmar x hx).2.1
  case e₁₁ => rw [hD₁]; exact fun x hx ↦ (hmar x hx).2.2.1
  case m₂ => rw [hD₁]; exact fun x hx ↦ (hmar x hx).2.2.2.1
  case m₃ => rw [hD₁]; exact fun x hx ↦ (hmar x hx).2.2.2.2
  case f₁ => exact fun y hy ↦ (L.output y hy).collarFlow
  case f₂ => exact fun y hy ↦ (L.output y hy).chainLink.isFlowArgument.isFlowBase
  case f₃ => exact fun y hy a ha ↦ (L.output y hy).secondConfig.eq_gauge a (bondsIn_mono hT ha)
  case f₆ => exact fun y hy b hb ↦ ⟨(L.analytic y hy).1.config b (bondsIn_mono hoX hb), (L.analytic y hy).2.1 b (bondsIn_mono hoX hb)⟩
  case f₇ => exact L.real.mono fun x hx ↦ ⟨fun b hb ↦ hx.1 b (bondsIn_mono hoX hb), fun x' hx' ↦ hx.2 x' (hT (hos hx'))⟩
  case l₁ => exact hv₂
  case l₃ => rw [S.hpΩ, DomainSeq.Ω_zero]; exact C.toScales.toTorus_univ
  case l₄ => rw [hΩ, show S.ℓ.Ω 0 = Finset.univ from S.ℓ.toDomainSeq.Ω_zero]; exact C.toScales.toTorus_univ
  case l₅ => exact C.toScales.toTorus_mono hoX₂
  case l₆ => exact fun z ↦ by rw [hP₀, Form1.cast_cast]; exact (Form1.cast_rfl _).symm
  case c₂ => exact K.hϱ.trans (by push_cast; rw [S.hCL])
  case c₁₀ => rw [K.hν.1]; exact B.Kₘ.a₀v_pos.le
  case c₁₁ => rw [K.hν.1]; exact B.ha₀
  case c₁₄ => exact crc
  case c₁₅ => exact L.centre_le.1
  case c₁₆ => exact L.centre_le.2
  case a₂ => exact fun y hy i hi b hb ↦ ⟨(fch y hy i hi b hb).1, fun h ↦ by
      obtain ⟨u, h₁, h₂⟩ := (fch y hy i hi b hb).2.1 h
      exact ⟨u, chart (hrad _) h₁, chart (hrad _) h₂⟩, (fch y hy i hi b hb).2.2⟩
  case a₃ => exact fun i hi b hb ↦ ⟨(cch i hi b hb).1, by
      obtain ⟨u, h₁, h₂⟩ := (cch i hi b hb).2
      exact ⟨u, chart (hrad _) h₁, h₂⟩⟩
  case a₈ =>
    intro y hy x hx
    have H' := L.output y hy
    rw [L.gauge_eq] at H'
    have e : S.centre = S.A.centre.chainOf S.ξ.treated (S.v (y * Complex.I)).f := by rw [h0 y hy]
    rw [e] at H'
    obtain ⟨e', he', hn, hk⟩ := (hg.outerStageSecond (D := S.D) hst (S.v (y * Complex.I)) (pieceParameterLine S.s (y * Complex.I)) H').2.2.2.2.2 x hx
    refine ⟨e', he', hn.trans n₁₁, ?_⟩
    rw [hq', L.gauge_eq]
    exact hk
  case gY₂ => exact CubeGrid.isUnion_unionSites S.D.Y₂
  case e₁ => exact (Nat.le_self_pow (n := C.eM) (by have h : 1 ≤ C.eM := n₂₀; omega) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  case l₂ => rw [S.Φ.D₀.size_eq_N0]; exact (Nat.le_mul_of_pos_right 4 (Nat.pow_pos S.Φ.D₀.toSeqDom.Lpos)).trans_lt hN
  obtain ⟨W, F, w, wa, Fa, wwa, wr, hf⟩ := call
  obtain ⟨v, hvc, hvk, hvn⟩ := hgau L B₃ cuni ccol cax crc T' hne
  obtain ⟨g, 𝔥, p, m, l, m₂, l₂, m', l', c₁, c₂, c₃, c₄, c₅, c₆, ⟨e₁, e₂, e₃, e₄⟩, e₅, e₆⟩ := hfor (hfirst.mono (min_le_right _ _)) hcomp L Ω T₁ T₂ T' hΩ hT₁ hT₂ hT' hfar hsh hne
  have hUg : ∀ x, g x ∈ G.carrier := c₁.2.2.1
  -- the two gauge fields agree on the reading set
  have hUf : S.field = S.centre.base.toConfig := by
    change S.p.U.cast S.Φ.D₀.size_eq_N0.symm = _
    rw [S.hpU]
    funext μ x
    rw [Config.cast_apply_eq, Config.cast_apply_eq, Site.cast_cast_symm]
  have hUU : EqOnBondsIn S.A.outerReadingSet S.realField S.field := by
    rw [hUf]
    exact (SupportField.eqOnBondsIn_toConfig_extend_restrict S.setting₂.X S.centre.base 1).mono hoX
  have hUr : ∀ μ x, S.field.cast S.Φ.D₀.size_eq_N0 μ x ∈ G.carrier := fun μ x ↦ by
    rw [hUf, Config.cast_apply_eq]
    exact (S.centre.base μ _).2
  have hcg {Ω' : ℕ → Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT))} {j : ℕ} {Y : Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT))} {X : Finset (Site C.size)} {b CJ : ℝ} {d s₀ s₁ : ℕ → ℝ}
      {Ub : Config N (SequenceAverages.N0 S.Φ.D₀.toSeqDom)} {J : Form1 N (SequenceAverages.N0 S.Φ.D₀.toSeqDom)} {P : BaseForms N S.Φ.D₀.toSeqDom} (hj : j ≤ S.n) (hY : Y = C.toScales.toTorus X) (hX : X ⊆ S.A.outerReadingSet)
      (h : ExplicitConditions S.Φ.D₀.toSeqDom G b Ω' j Y d s₀ s₁ CJ Ub J (S.realField.cast S.Φ.D₀.size_eq_N0) P.A P.K P.ψ P.p) :
      ExplicitConditions S.Φ.D₀.toSeqDom G b Ω' j Y d s₀ s₁ CJ Ub J (S.field.cast S.Φ.D₀.size_eq_N0) P.A P.K P.ψ P.p :=
    h.congr ((Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right S.Φ.D₀.toSeqDom.Lpos hj)).trans_lt hN) (EqOnBondsOf.refl _ _) (fun _ _ _ ↦ rfl) (ZoneSetup.zoneReadCastBonds S.Φ.D₀ hY (hUU.mono hX)) hUr h.pair_mem
  have hhg {Ω' : ℕ → Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT))} {j : ℕ} {Y : Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT))} {X : Finset (Site C.size)} {b : ℝ} {t : ℕ → ℝ} {A : Form1 N (SequenceAverages.N0 S.Φ.D₀.toSeqDom)}
      (hY : Y = C.toScales.toTorus X) (hX : X ⊆ S.A.outerReadingSet) (h : HasHolderBound S.Φ.D₀.toSeqDom b Ω' j Y t (S.realField.cast S.Φ.D₀.size_eq_N0) A) : HasHolderBound S.Φ.D₀.toSeqDom b Ω' j Y t (S.field.cast S.Φ.D₀.size_eq_N0) A :=
    ZoneSetup.zoneReadCongr h (ZoneSetup.zoneReadCastBonds S.Φ.D₀ hY (hUU.mono hX))
  -- the numbers
  have hns := hv.narrowScale_mem hβ₀ (σ := 1 / 4) (by norm_num) (by norm_num)
  have hnar₀ (i : ℕ) : S.outerRadii.ρ₀ i ≤ S.radii.ρ₀ i := mul_le_of_le_one_left (hv.ρ₀_nonneg i) hns.2
  have hnar₁ (i : ℕ) : S.outerRadii.ρ₁ i ≤ S.radii.ρ₁ i := mul_le_of_le_one_left (hv.ρ₁_nonneg i) hns.2
  have hlar₀ (i : ℕ) : S.outerRadii.factor .large S.n i * S.outerRadii.ρ₀ i ≤ (S.radii.narrow (1 / 2)).factor .large S.n i * (S.radii.narrow (1 / 2)).ρ₀ i := hv.outer_large hβ₀ S.n i (hv.ρ₀_nonneg i)
  have hlar₁ (i : ℕ) : S.outerRadii.factor .large S.n i * S.outerRadii.ρ₁ i ≤ (S.radii.narrow (1 / 2)).factor .large S.n i * (S.radii.narrow (1 / 2)).ρ₁ i := hv.outer_large hβ₀ S.n i (hv.ρ₁_nonneg i)
  have hsmr {ρ : StepRadii} (hρ : ρ.IsValid N S.Φ.D₀.toSeqDom.L) (i : ℕ) : √N * ρ.ρ₀ i ≤ 1 / 512 ∧ √N * ρ.ρ₁ i ≤ 1 / 1024 ∧ ρ.ρ₁ i ≤ 1 / 1024 := by
    have hN₁ : (1 : ℝ) ≤ √N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
    have hL₁ : (28 : ℝ) ≤ (S.Φ.D₀.toSeqDom.L : ℝ) := by exact_mod_cast S.A.hL
    have h₁ : (S.Φ.D₀.toSeqDom.L : ℝ) ^ 2 * (ρ.ρ₀ i + ρ.ρ₁ i) ≤ 1 / (512 * √N) := hρ.small i
    have h₂ : 0 ≤ ρ.ρ₀ i := hρ.ρ₀_nonneg i
    have h₃ : 0 ≤ ρ.ρ₁ i := hρ.ρ₁_nonneg i
    have h₅ : 2 * (ρ.ρ₀ i + ρ.ρ₁ i) ≤ (S.Φ.D₀.toSeqDom.L : ℝ) ^ 2 * (ρ.ρ₀ i + ρ.ρ₁ i) :=
      mul_le_mul_of_nonneg_right ((by linarith only [hL₁] : (2 : ℝ) ≤ S.Φ.D₀.toSeqDom.L).trans (le_self_pow₀ (by linarith only [hL₁]) two_ne_zero)) (add_nonneg h₂ h₃)
    have h₆ : √N * (1 / (512 * √N)) = 1 / 512 := by field_simp
    have h₇ : √N * (2 * (ρ.ρ₀ i + ρ.ρ₁ i)) ≤ 1 / 512 := (mul_le_mul_of_nonneg_left (h₅.trans h₁) (zero_le_one.trans hN₁)).trans_eq h₆
    have h₈ : 0 ≤ √N * ρ.ρ₀ i := mul_nonneg (zero_le_one.trans hN₁) h₂
    have h₉ : ρ.ρ₁ i ≤ √N * ρ.ρ₁ i := le_mul_of_one_le_left h₃ hN₁
    have h₁₀ : 0 ≤ √N * ρ.ρ₁ i := mul_nonneg (zero_le_one.trans hN₁) h₃
    exact ⟨by linarith only [h₇, h₈, h₁₀], by linarith only [h₇, h₈], by linarith only [h₇, h₈, h₉]⟩
  have hβ₈ : S.outerRadii.β ≤ 1 / 8 := by
    change S.Φ.ρ.β ≤ 1 / 8
    rw [S.hρ]
    exact le_refl (1 / 8 : ℝ)
  have hq₀ : 0 ≤ S.small (κg K) := (hsmall₀ _ (hκg₀ K)).le
  have hqρ : S.small (κg K) ≤ S.radii.ρ₁ S.old := mul_le_of_le_one_left hρ₁₀ hκg₁
  have hq₁ : √N * S.small (κg K) ≤ 1 / 512 := (mul_le_mul_of_nonneg_left hqρ (Real.sqrt_nonneg _)).trans ((hsmr hv S.old).2.1.trans (by norm_num))
  have hq₂ : S.small (κg K) ≤ 1 / 1024 := hqρ.trans (hsmr hv S.old).2.2
  have hq₃ : 129 * S.small (κg K) ≤ S.small (κ K) := by
    have h : 129 * κg K * S.radii.ρ₁ S.old ≤ κ K * S.radii.ρ₁ S.old := mul_le_mul_of_nonneg_right (by linarith only [hκg₂, hκg₀ K]) hρ₁₀
    exact (mul_assoc _ _ _).symm.trans_le h
  have hq₄ : S.small (κg K) ≤ κg K := mul_le_of_le_one_right (hκg₀ K).le ((hsmr hv S.old).2.2.trans (by norm_num))
  -- the layers of the argument: on the treated region it is the top layer
  have htop (x : Site C.size) (hx : x ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω S.n) (i : ℕ) (hi : InLayer S.Φ.D₀.toSeqDom S.p.Ω S.n i (x.cast S.Φ.D₀.size_eq_N0)) : i = S.n := by
    refine hi.le.eq_or_lt.resolve_right fun hlt ↦ hi.notMem hlt ?_
    rw [S.hpΩ]
    exact S.Φ.D₀.ef_cast_mem_toTorus_iff.2 ((S.A.h𝒳.chainNewSeq S.A.hL).Ω_anti hlt hx)
  have hΩ₀ : Ω 0 = Set.univ := by
    rw [hΩ, show S.ℓ.Ω 0 = Finset.univ from S.ℓ.toDomainSeq.Ω_zero]
    exact C.toScales.toTorus_univ
  have hp₀ : S.p.Ω 0 = Set.univ := by
    rw [S.hpΩ, DomainSeq.Ω_zero]
    exact C.toScales.toTorus_univ
  have hanti : ∀ i < S.n, Ω (i + 1) ⊆ Ω i := fun i _ ↦ by
    rw [hΩ, hΩ]
    exact C.toScales.toTorus_mono (S.ℓ.toDomainSeq.Ω_anti (Nat.le_succ i))
  have hC4 : 4 < C.size := by
    rw [S.Φ.D₀.size_eq_N0]
    exact (Nat.le_mul_of_pos_right 4 (Nat.pow_pos S.Φ.D₀.toSeqDom.Lpos)).trans_lt hN
  have hs' (x : Site C.size) (hx : x ∈ T') : S.common.toDomSeq.sc x = S.old := by
    have h := (hne x hx).2.1
    rw [← hD₁] at h
    exact h
  have hold : S.old ≤ S.n := S.lt.le
  have hPA (z : ℂ) : (P₀ z).A = Form1.cast S.Φ.D₀.size_eq_N0 (Form1.cast S.Φ.D₀.size_eq_N0.symm (S.Fz z).A) := by
    rw [hP₀, Form1.cast_cast]
    exact (Form1.cast_rfl _).symm
  subst hTT hTS hTN
  refine ⟨W, F, w, L.k₂, g, v, 𝔥, p, m, l, m₂, l₂, S.small (κg K), S.small (κg K), S.small (κg K), m', l', fun y hy ↦ ⟨wa y hy, Fa y hy, wwa y hy⟩, wr, fun y hy ↦ ?_, c₁, c₂, c₃, c₄, c₅, c₆,
    ⟨hq₀, e₁, e₂, e₃, e₃, hq₁, hq₂.trans (by norm_num), e₄⟩, fun x hx ↦ ?_, fun y hy x hx ↦ ⟨?_, hvk y hy x hx⟩, fun y hy x hx ↦ ?_⟩
  · obtain ⟨f₁, -, f₂, f₃, f₄, ⟨𝔢, Fe, hFe, heq, hexc⟩, -⟩ := hf y hy
    have hpm : ∀ μ x, W (y * Complex.I) μ x ∈ G.complexified := f₂.pair_mem
    have hex' := aex y hy
    refine ⟨S.config₁_eq (y * Complex.I) ▸ f₁, S.hβd ▸ hcg le_rfl rfl Finset.Subset.rfl (f₂.mono_products hβd.1.le hΩ₀ hanti Set.Subset.rfl (fun i _ ↦ hlar₀ i) (fun i _ ↦ hlar₁ i) (zero_le_one.trans hv₂.one_le_CJ)), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- the shells
      have hsh' : ∀ x ∈ T₂, ∀ i ≤ S.n, x ∈ layerOf S.ℓ.Ω S.n T₂ i → ∀ m, InLayer S.Φ.D₀.toSeqDom S.p.Ω S.n m (x.cast S.Φ.D₀.size_eq_N0) → i < m ∧ i ≤ S.common.toDomSeq.sc x ∧ S.common.toDomSeq.sc x ≤ m ∧
          20 * S.outerRadii.CJ * S.outerRadii.Cα * (C.spacing i / S.common.spacingAt x * S.excess ⟨δ, C₀, Cm, Cd, A₀, c₀, ϱ, rF, Am, Bm, Kg, hδ, hC₀, hCm, hCd, hA₀, hc₀, hrF, hAm, hBm, hKg⟩ κx σ ϱd s x) ≤
            min (S.outerRadii.β * S.outerRadii.θ / 2) ((1 - S.outerRadii.θ) * (1 - S.outerRadii.β)) * S.outerRadii.ρ₀ i := fun x hx i hi hxi m hm ↦ by
        obtain ⟨h₁, h₂, -, h₃, -⟩ := rlay x (hT₂ hx) i hi (layerOf_mono S.ℓ.Ω S.n hT₂ i hxi) m hm
        have hlt : i < m := by
          rw [htop x (hsh x hx).1 m hm]
          refine hi.lt_of_ne fun h ↦ (hsh x hx).2 ?_
          subst h
          unfold layerOf at hxi
          rw [ite_eq_right (lt_irrefl _)] at hxi
          exact (Finset.mem_inter.1 hxi).2
        exact ⟨hlt, h₁, h₂, h₃ hlt⟩
      have key := hexc.shellConditions (D := S.common) (β := S.outerRadii.β) (θ := S.outerRadii.θ) (CJ := S.outerRadii.CJ) (Cα := S.outerRadii.Cα) (ρ₀ := S.outerRadii.ρ₀)
        (ρ₁ := S.outerRadii.ρ₁) (n := S.n) (Ω := S.p.Ω) (Ω' := Ω) (Λ := S.ℓ.Ω) (Y := C.toScales.toTorus S.pairSites₂) (Y' := C.toScales.toTorus T₂) (X := S.A.outerReadingSet) (X' := T₂) (P := P₀ (y * Complex.I)) S.Φ.D₀ B.hG hT₂ hΩ rfl
        (C.toScales.toTorus_mono (hT₂.trans hoX₂)) S.A.hL hC4 (by linarith only [hv₂.half_le]) hv₂.lt_one.le hv₂.β_nonneg hβ₈ hβd.1.le hv₂.one_le_CJ hv₂.one_le_Cα hv₂.ρ₀_nonneg hv₂.ρ₁_nonneg
        hv₂.growth₀ hv₂.growth₁ hv₂.ρ₀_le (fun i ↦ (hsmr hv₂ i).1) (fun i ↦ (hsmr hv₂ i).2.2) hp₀ (hPA _) hex' (fun x hx ↦ rX x (hT₂ hx)) hsh' hpm heq
      rw [← hFe] at key
      exact S.hβd ▸ hcg le_rfl rfl hT₂ (key.mono_products hβd.1.le hΩ₀ hanti Set.Subset.rfl (fun i _ ↦ mul_le_mul_of_nonneg_left (hnar₀ i) (by norm_num)) (fun i _ ↦ mul_le_mul_of_nonneg_left (hnar₁ i) (by norm_num)) (zero_le_one.trans hv₂.one_le_CJ))
    · -- the transition, in the unit of the old region
      have key := hexc.nearConditions (D := S.common) (CJ := S.outerRadii.CJ) (Cα := S.outerRadii.Cα) (d := fun i ↦ S.outerRadii.θ * layerFactor S.outerRadii.β S.n i)
        (ρ₀ := S.outerRadii.ρ₀) (ρ₁ := S.outerRadii.ρ₁) (n := S.n) (h := S.old) (Ω := S.p.Ω) (Y := C.toScales.toTorus S.pairSites₂) (Y' := C.toScales.toTorus T') (X := S.A.outerReadingSet) (X' := T') (P := P₀ (y * Complex.I)) S.Φ.D₀ B.hG hT' rfl
        (C.toScales.toTorus_mono (hT'.trans hoX₂)) S.A.hL hC4 hβd.1.le hv₂.one_le_CJ hv₂.one_le_Cα hp₀ (hPA _) hex' (v₀ := S.small (κg K)) (v₁ := S.small (κg K)) hq₀ hq₀ (le_mul_of_one_le_left hq₀ hv₂.one_le_Cα) hq₁ hq₂
        (fun x hx ↦ ⟨hs' x hx, ((rnear x (hT' hx)).2 (hne x hx).1 (hs' x hx)).2.2.1⟩)
        (fun x hx i hi ↦ by
          obtain ⟨h₁, h₂, h₃, -⟩ := ((rnear x (hT' hx)).2 (hne x hx).1 (hs' x hx)).2.2.2 i hi
          exact ⟨h₁, h₂, h₃⟩) hpm heq
      rw [← hFe] at key
      exact S.hβd ▸ hcg hold rfl hT' key
    · have h := hhg rfl Finset.Subset.rfl f₃
      rw [S.hβd] at h
      exact fun i x hi μ ν x' γ h₁ h₂ h₃ h₄ ↦ (h i x hi μ ν x' γ h₁ h₂ h₃ h₄).trans (hlar₁ i)
    · -- the modulus in the shells
      have key := f₄ (n' := S.n) (Ω'' := Ω) (Y'' := C.toScales.toTorus T₂) (Λ' := S.ℓ.Ω) (X' := T₂) (r := fun i ↦ 1 / 8 * S.outerRadii.ρ₁ i) le_rfl hΩ₀ hΩ rfl hT₂ (C.toScales.toTorus_mono (hT₂.trans hoX₂)) fun x hx i hi hxi m hm ↦ by
        obtain ⟨h₁, h₂, -, -, h₃, h₄, h₅⟩ := rlay x (hT₂ hx) i hi (layerOf_mono S.ℓ.Ω S.n hT₂ i hxi) m hm
        have hlt : i < m := by
          rw [htop x (hsh x hx).1 m hm]
          refine hi.lt_of_ne fun h ↦ (hsh x hx).2 ?_
          subst h
          unfold layerOf at hxi
          rw [ite_eq_right (lt_irrefl _)] at hxi
          exact (Finset.mem_inter.1 hxi).2
        refine ⟨h₁, h₂, h₃, ?_⟩
        have h := layerFactor_shell_le (S := S.Φ.D₀.toSeqDom) (n := S.n) (r := S.outerRadii.ρ₁) S.A.hL (by linarith only [hv₂.half_le]) hv₂.lt_one.le hv₂.β_nonneg hβ₈ hlt hv₂.ρ₁_nonneg hv₂.growth₁ (h₅ hlt)
        rwa [S.Φ.D₀.sp_toSeqDom, S.Φ.D₀.sp_toSeqDom] at h
      have key' := hhg rfl hT₂ key
      rw [S.hβd] at key'
      exact fun i x hi μ ν x' γ h₁ h₂ h₃ h₄ ↦ (key' i x hi μ ν x' γ h₁ h₂ h₃ h₄).trans (mul_le_mul_of_nonneg_left (hnar₁ i) (by norm_num))
    · -- the modulus at the transition
      have key := f₄ (n' := S.old) (Ω'' := fun _ ↦ Set.univ) (Y'' := C.toScales.toTorus T') (Λ' := fun _ ↦ Finset.univ) (X' := T') (r := fun _ ↦ S.small (κg K)) hold rfl (fun _ ↦ C.toScales.toTorus_univ.symm) rfl hT' (C.toScales.toTorus_mono (hT'.trans hoX₂))
        fun x hx i hi hxi m hm ↦ by
          have hi' : i = S.old := by
            refine hi.eq_or_lt.resolve_right fun hlt ↦ ?_
            unfold layerOf at hxi
            rw [ite_eq_left hlt, Finset.sdiff_self, Finset.inter_empty] at hxi
            exact absurd hxi (Finset.notMem_empty _)
          subst hi'
          obtain ⟨h₁, -, -, h₂⟩ := ((rnear x (hT' hx)).2 (hne x hx).1 (hs' x hx)).2.2.2 m hm
          exact ⟨(hs' x hx).ge, (hs' x hx).trans_le h₁, h₂⟩
      have key' := hhg rfl hT' key
      rwa [S.hβd] at key'
    · -- the supremum in the unit of a neighbouring layer
      intro x hx i hi x' hd hc
      have hF₀ : (F (y * Complex.I)).A = Form1.cast S.Φ.D₀.size_eq_N0 (Form1.cast S.Φ.D₀.size_eq_N0.symm (F (y * Complex.I)).A) := by rw [Form1.cast_cast, Form1.cast_rfl]
      have g₂ := hcg le_rfl rfl Finset.Subset.rfl f₂
      rw [hF₀] at g₂
      refine (g₂.unitNorm_le_of_d1_le (ℓ := S.ℓ) (n := S.n) (X := S.A.outerReadingSet) S.Φ.D₀ n₂₀ hΩ (fun m hm ↦ ?_) hi hd hc).trans (by norm_num)
      have h₁ : (C.L : ℝ) ^ 2 * (S.outerRadii.ρ₀ m + S.outerRadii.ρ₁ m) ≤ 1 / (512 * √N) := hv₂.small m
      have h₂ : 0 ≤ (C.L : ℝ) ^ 2 * S.outerRadii.ρ₀ m := mul_nonneg (sq_nonneg _) (hv₂.ρ₀_nonneg m)
      have h₃ : 1 / (512 * √(N : ℝ)) ≤ 1 / 512 := one_div_le_one_div_of_le (by norm_num) (by linarith only [(Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le) : (1 : ℝ) ≤ √N)])
      have h₄ : (C.L : ℝ) ^ 2 * (S.outerRadii.factor .large S.n m * S.outerRadii.ρ₁ m) ≤ (C.L : ℝ) ^ 2 * S.outerRadii.ρ₁ m :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hv₂.ρ₁_nonneg m) (hv₂.factor_mem (S := S.Φ.D₀.toSeqDom) .large hm).2) (sq_nonneg _)
      linarith only [h₁, h₂, h₃, h₄]
  · obtain ⟨b, hb, hb', e⟩ := e₅ x hx
    obtain ⟨e', he', hn, hk⟩ := hvc x hx
    exact ⟨b, hb, e', he', hb', hn, by rw [e, hk, mul_assoc]⟩
  · obtain ⟨b, hb, hb', e⟩ := (hf y hy).2.1 x hx
    refine ⟨b, hb, hb'.trans ?_, e⟩
    change _ ≤ if x ∈ T' then S.small (κ K) else κ K
    split_ifs with h
    · obtain ⟨h₀, h₁, -⟩ := (rnear x hx).2 (hne x h).1 (hs' x h)
      linarith only [h₀, h₁, hq₃]
    · have h₁ := (rnear x hx).1
      linarith only [h₁, hκg₂, hκg₀ K, (rη x).2.trans (min_le_right _ _)]
  · -- the comparison with the gauge of the argument
    obtain ⟨b, -, hb', e⟩ := (hf y hy).2.1 x hx
    obtain ⟨hk, ho, hi⟩ := hvn y hy x hx
    obtain ⟨hr₀, hr₁⟩ : 0 < S.siteRoom x ∧ S.siteRoom x ≤ 1 := siteRoom_pos (S := S) (x := x) (hdat.1 x)
    obtain ⟨h₁, h₂⟩ := rη' x hx
    have hκg₃ : 2 ^ 13 * κg K ≤ κr K := by linarith only [(hκg K).trans_le (min_le_right _ _), min_le_left (κr K) 1]
    have hκg₄ : κg K ≤ 1 / 2 ^ 13 := by linarith only [(hκg K).trans_le (min_le_right _ _), min_le_right (κr K) 1]
    obtain ⟨ε, hε⟩ : ∃ ε, ε = κg K * S.siteRoom x := ⟨_, rfl⟩
    have hε₀ : 0 ≤ ε := by rw [hε]; exact mul_nonneg (hκg₀ K).le hr₀.le
    have hε₁ : ε ≤ 1 / 2 ^ 13 := by rw [hε]; exact (mul_le_of_le_one_right (hκg₀ K).le hr₁).trans hκg₄
    have hε₂ : 8 * (258 * ε) ≤ κr K * S.siteRoom x := by
      have h := mul_le_mul_of_nonneg_right hκg₃ hr₀.le
      rw [mul_assoc, ← hε] at h
      linarith only [h, hε₀]
    rw [← hε] at h₁ h₂ ho hi
    have hb₁ : ‖(b : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 129 * ε := hb'.trans (by linarith only [h₁, h₂])
    have hb₂ : AnchorBound b (258 * ε) := ⟨hb₁.trans (by linarith only [hε₀]), (Units.norm_inv_sub_one_le_two_mul b hb₁ (by linarith only [hε₁])).trans_eq (by ring)⟩
    have hε₃ : ε ≤ 258 * ε := by linarith only [hε₀]
    have hε₄ : 258 * ε ≤ 1 / 16 := by linarith only [hε₁]
    refine IsNearSite.of_siteRoom (S := S) (x := x) hx (fun h ↦ ?_) (fun h ↦ ?_) fun o ho' hx' ↦ ?_
    · rw [e]
      exact (GaugeGroup.NearGroup.of_factor (hUg x) hb₂ hk ((ho h).mono hε₃) hε₄).mono hε₂
    · have h' : G.NearGroup ((L.k₂ (y * Complex.I) x)⁻¹ * 1) (258 * ε) := by rw [mul_one]; exact (hi h).mono hε₃
      rw [e, ← mul_one (g x * _)]
      exact (GaugeGroup.NearGroup.of_factor (hUg x) hb₂ hk h' hε₄).mono hε₂
    · have h' := e₆ y hy x hx o ho' hx'
      rw [← hε] at h'
      rw [e]
      exact (AnchorBound.of_factor (hUg x) hb₂ hk (h'.mono hε₃) hε₄).mono hε₂

end CoreLean.WilsonLoop

end
