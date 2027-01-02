module

public import CoreLean.WilsonLoop.Core.OperationFlowBase
public import CoreLean.WilsonLoop.Core.OperationLinkMaps
public import CoreLean.WilsonLoop.Core.OperationMember
public import CoreLean.WilsonLoop.Core.OperationPairForms
public import CoreLean.WilsonLoop.Core.OperationSecondCentre
public import CoreLean.WilsonLoop.Core.PlainEvaluationGauge

/-!
# The centre of the second link of an argument

Core, the proof of `prop:second-configuration`, "The regular data and the link": at the gauge field of an argument the regular data of the second configuration are those of a link, `h₀𝖥^rh₀⁻¹` with data `𝖥^r` near the averages of the gauge field, and the transformation `h₀` is `1` outside the boxes.

* `forSmall_secondLinkCentre`: **for the arguments of an operation, at small couplings**, with a distance of the data from the averages as small as one likes.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The centre of the second link at the gauge field of an argument** (Core, the proof of `prop:second-configuration`, "The regular data and the link"): for small couplings the regular data of the second configuration are, at every stage, those of a link over the gauge field, for a transformation with values in `G` which is `1` outside the boxes at the points of the determining set. The distance `ϑ` of the data from the averages of the gauge field is any positive function of the constants. -/
theorem forSmall_secondLinkCentre [ConnectedSpace G.carrier] (B : OperationBase G) {ϑ : OperationConstants G B → ℝ} (hϑ : ∀ K, 0 < ϑ K) :
    ∃ (m₀ e₀ : ℕ) (ε₀ ϱ₀ : ℝ) (Cr : OperationConstants G B → ℝ), 0 < ε₀ ∧ ∀ K : OperationConstants G B, m₀ ≤ K.eMc → e₀ ≤ K.e → K.nb.ε ≤ ε₀ → K.nb.η ≤ ε₀ * K.nb.ε → ϱ₀ ≤ K.nb.ϱ → ∀ Cb : ℝ, 0 < Cb → Cr K.sizeFree ≤ Cb →
      ∀ (T : ThresholdData) (f c ϖ : ℝ), 1 ≤ f → 0 < c → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ →
        ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n) (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G)
          (p : PairData S.Φ.D₀.toSeqDom N) (Pz : ℂ → PairData S.Φ.D₀.toSeqDom N) (Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom), S.IsArgumentFamily Cb 𝒟 Yp fc p Pz Fz →
          ∀ D ∈ 𝒟, ∃ h₂ : Site C.size → G.carrier,
            (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).IsLinkCentre S.A.𝔫.cubeTest.hr S.A.𝔫.cubeTest.hG K.ν (ϑ K)
              (SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X (S.A.centre.chainOf S.ξ.treated fc).base)
              (fun x ↦ (h₂ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (S.A.h𝒳.secondLink S.A.𝔫.toBoundaryParams S.A.hL (S.A.centre.chainOf S.ξ.treated fc)) ∧
            ∀ x ∈ (C.pi n S.t.1.label.ord_le).unionSites D.Y₂ \ S.t.1.label.treatedBoxRegion (S.op n).toOperationParams S.ξ.treated,
              (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).cellGauge (fun x ↦ (h₂ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) x = 1 := by
  obtain ⟨m₁, e₁, ε₁, ϱ₁, A, KΛ, hε₁, hA, hKΛ, HB⟩ := forSmall_linkBases B (ϑ := fun _ ↦ 1) fun _ ↦ one_pos
  obtain ⟨m₂, ε₂, ν, hε₂, HM⟩ := forSmall_linkMaps B
  obtain ⟨c₀, hc₀, HA⟩ := AreSmallOld.exists_centreArguments (G := G) B.hr B.L
  obtain ⟨-, HC⟩ := (AreSmallOld.exists_isLinkCentre_of_isFirstOutput (G := G) B.hr B.hG B.L).choose_spec
  have hr₁ : secondLinkRadius B.hr B.hG B.L ≤ (AreSmallOld.exists_isLinkCentre_of_isFirstOutput (G := G) B.hr B.hG B.L).choose :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have HC' (K : OperationConstants G B) := HC (K₁ := (ν K.sizeFree).K₁) (ϑf := ϑ K) (ν K.sizeFree).one_le.2.2.2 (hϑ K)
  choose c₄ hc₄ HC' using HC'
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = secondLinkRadius B.hr B.hG B.L := ⟨_, rfl⟩
  have hr₀' : 0 < r₀ := hr₀ ▸ secondLinkRadius_pos B.hr B.hG B.L
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (|B.Kd.B₆| + 1) * (|B.Kd.Cd| + 1) := ⟨_, rfl⟩
  have hd₀ : 0 < d := hd ▸ by positivity
  refine ⟨max m₁ (max m₂ (B.Kₘ.eM₁ + B.Kₘ.R₂)), e₁, min ε₁ (min ε₂ (r₀ / d)), ϱ₁, fun K ↦ max (2 * K.Cα) (2 * (ν K).C₃), lt_min hε₁ (lt_min hε₂ (div_pos hr₀' hd₀)), ?_⟩
  intro K hm he hε hη hϱ Cb hCb hCr T f c ϖ hf hc hϖ h₁ h₂ h₃
  have hL₀ : 0 < B.L := (by norm_num : 0 < 28).trans_le B.hL
  have hf₀ : 0 < f := one_pos.trans_le hf
  have hCbα : 2 * K.Cα ≤ Cb := (le_max_left _ _).trans hCr
  have hCb₃ : 2 * (ν K.sizeFree).C₃ ≤ Cb := (le_max_right _ _).trans hCr
  have hB₈ : 0 ≤ K.B₈ := zero_le_one.trans K.hfree.one_le
  have hC₂₄ : 0 ≤ (ν K.sizeFree).C₂₄ := zero_le_one.trans (ν K.sizeFree).one_le.2.1
  have hεd : d * K.nb.ε ≤ r₀ := (mul_le_mul_of_nonneg_left (hε.trans ((min_le_right _ _).trans (min_le_right _ _))) hd₀.le).trans (mul_div_cancel₀ r₀ hd₀.ne').le
  have hMc : B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc := B.Kₘ.R₂_mul_M₁_le_pow (((le_max_right _ _).trans (le_max_right _ _)).trans hm)
  -- the numbers
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (B.L : ℝ) ^ K.e := ⟨_, rfl⟩
  have hM₁ : 1 ≤ M := hM ▸ one_le_pow₀ (Nat.one_le_cast.2 hL₀)
  have hM₀ : 0 < M := one_pos.trans_le hM₁
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = |B.CR| * Cb + A * (|B.CR| * Cb + 1) + KΛ * M * Cb + ((ν K.sizeFree).C₂₄ + 32000 * K.B₈) * M ^ 7 * Cb := ⟨_, rfl⟩
  have hA₀ : 0 < A := one_pos.trans_le hA
  have hσ₀ : 0 ≤ σ := by rw [hσ]; positivity
  obtain ⟨m, hm'⟩ : ∃ m : ℝ, m = min (min (c₄ K) (ν K.sizeFree).ϑ₁) (min c₀ (min (regAvgSmallConst G B.r B.L) (1 / 16))) := ⟨_, rfl⟩
  have hm₀ : 0 < m := hm' ▸ lt_min (lt_min (hc₄ K) (ν K.sizeFree).pos.1) (lt_min hc₀ (lt_min (regAvgSmallConst_pos G B.hr.pos hL₀) (by norm_num)))
  have hm₄ : m ≤ c₄ K := hm' ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hmϑ : m ≤ (ν K.sizeFree).ϑ₁ := hm' ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hmc : m ≤ c₀ := hm' ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hmr : m ≤ regAvgSmallConst G B.r B.L := hm' ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm16 : m ≤ 1 / 16 := hm' ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 1 + c + M * σ := ⟨_, rfl⟩
  have hMσ : 0 ≤ M * σ := mul_nonneg hM₀.le hσ₀
  have hQ₁ : 1 ≤ Q := by linarith only [hQ, hc, hMσ]
  have hQ₀ : 0 < Q := one_pos.trans_le hQ₁
  have hτ : 0 < m / Q := div_pos hm₀ hQ₀
  have hle {x e : ℝ} (hx : x ≤ m / Q) (he₀ : 0 ≤ e) (he : e ≤ Q) : e * x ≤ m :=
    (mul_le_mul_of_nonneg_left hx he₀).trans ((mul_le_mul_of_nonneg_right he hτ.le).trans (mul_div_cancel₀ m hQ₀.ne').le)
  refine ((HB K ((le_max_left _ _).trans hm) he (hε.trans (min_le_left _ _)) (hη.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) K.hε.1.le)) hϱ Cb hCb.le T f c ϖ hf hϖ h₁ h₂ h₃).and
    ((HM K (((le_max_left _ _).trans (le_max_right _ _)).trans hm) (hε.trans ((min_le_right _ _).trans (min_le_left _ _))) Cb hCb T f c ϖ hf hϖ h₁ h₂ h₃).and (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hτ 8))).mono fun a C hnum n S 𝒟 Yp fc p Pz Fz hP D hD ↦ ?_
  obtain ⟨hbase, hmaps, hpos, hsm, -, -, hR⟩ := hnum
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hCM : (C.M : ℝ) = M := by rw [hM, CubeSystem.M, S.hCL, S.hCe]; push_cast; rfl
  have hρ₀ : S.Φ.ρ.ρ₀ n ≤ m / Q := by
    rw [S.hρ]
    exact (div_le_self (hpos (min n C.k) (min_le_right _ _)).2.2.2.2.1.le hf).trans (hsm (min n C.k) (min_le_right _ _)).2.2.2.1
  have hρ₁ : S.Φ.ρ.ρ₁ n ≤ m / Q := by
    rw [S.hρ]
    exact (div_le_self (hpos (min n C.k) (min_le_right _ _)).2.2.2.2.2.le hf).trans (hsm (min n C.k) (min_le_right _ _)).2.2.2.2
  have hρ₁n : 0 < S.Φ.ρ.ρ₁ n := by
    rw [S.hρ]
    exact div_pos (hpos (min n C.k) (min_le_right _ _)).2.2.2.2.2 hf₀
  have hcρ : 4 * (c * S.Φ.ρ.ρ₀ n) ≤ 1 / 4 := by
    have k₁ : c * S.Φ.ρ.ρ₀ n ≤ m := hle hρ₀ hc.le (by linarith only [hQ, hMσ])
    linarith only [k₁, hm16]
  have hreg : S.Φ.ρ.ρ₀ n ≤ regAvgSmallConst G B.r B.L := (hρ₀.trans (div_le_self hm₀.le hQ₁)).trans hmr
  obtain ⟨ε, hεe⟩ : ∃ ε : ℝ, ε = Cb * S.Φ.ρ.ρ₁ n := ⟨_, rfl⟩
  have hε₀ : 0 < ε := hεe ▸ mul_pos hCb hρ₁n
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = B.CR * ε := ⟨_, rfl⟩
  obtain ⟨tΛ, htΛ⟩ : ∃ tΛ : ℝ, tΛ = KΛ * (B.L : ℝ) ^ K.e * ε := ⟨_, rfl⟩
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : ℝ, τ₀ = A * (B.CR * ε + S.Φ.ρ.ρ₁ n) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (ν K.sizeFree).C₂₄ * (C.M : ℝ) ^ 7 * ε := ⟨_, rfl⟩
  obtain ⟨β', hβ'⟩ : ∃ β' : ℝ, β' = 32000 * K.B₈ * (C.M : ℝ) ^ 7 * ε := ⟨_, rfl⟩
  obtain ⟨ς, hς⟩ : ∃ ς : ℝ, ς = t + τ₀ + tΛ + (β + β') := ⟨_, rfl⟩
  have hβ₀ : 0 ≤ β := by rw [hβ]; positivity
  have hβ₀' : 0 ≤ β' := by rw [hβ']; positivity
  have htΛ₀ : 0 ≤ tΛ := by rw [htΛ]; positivity
  obtain ⟨-, -, hbD⟩ := hbase n S 𝒟 Yp fc p Pz Fz hP
  obtain ⟨Zr, Zr₂, ⟨hrad, -⟩, hZ, hZ₂, -, ⟨gc₀, hgc₀⟩, gc₂, hgc₂⟩ := hbD D hD
  rw [← hεe, ← ht] at hZ
  rw [← hεe, ← ht, ← htΛ] at hZ₂
  rw [← hεe, ← hτ₀] at hgc₀ hgc₂
  have ht₀ : 0 ≤ t := hZ.nonneg
  have hτ₀' : 0 ≤ τ₀ := by
    rw [hτ₀, ← ht]
    exact mul_nonneg hA₀.le (add_nonneg ht₀ hρ₁n.le)
  have hς₀ : 0 ≤ ς := by linarith only [hς, ht₀, hτ₀', htΛ₀, hβ₀, hβ₀']
  have hςσ : ς ≤ σ * S.Φ.ρ.ρ₁ n := by
    have k₁ : t ≤ |B.CR| * Cb * S.Φ.ρ.ρ₁ n := by
      rw [ht, hεe, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hCb.le) hρ₁n.le
    have k₂ : τ₀ ≤ A * (|B.CR| * Cb * S.Φ.ρ.ρ₁ n + S.Φ.ρ.ρ₁ n) := by
      rw [hτ₀, ← ht]
      exact mul_le_mul_of_nonneg_left (add_le_add_left k₁ _) hA₀.le
    have k₃ : tΛ = KΛ * M * Cb * S.Φ.ρ.ρ₁ n := by rw [htΛ, hεe, hM]; ring
    have k₄ : β + β' = ((ν K.sizeFree).C₂₄ + 32000 * K.B₈) * M ^ 7 * Cb * S.Φ.ρ.ρ₁ n := by rw [hβ, hβ', hεe, hCM]; ring
    calc ς ≤ |B.CR| * Cb * S.Φ.ρ.ρ₁ n + A * (|B.CR| * Cb * S.Φ.ρ.ρ₁ n + S.Φ.ρ.ρ₁ n) + KΛ * M * Cb * S.Φ.ρ.ρ₁ n + ((ν K.sizeFree).C₂₄ + 32000 * K.B₈) * M ^ 7 * Cb * S.Φ.ρ.ρ₁ n := by linarith only [hς, k₁, k₂, k₃, k₄]
      _ = σ * S.Φ.ρ.ρ₁ n := by rw [hσ]; ring
  have hMς : C.M * ς ≤ m := by
    rw [hCM]
    calc M * ς ≤ M * (σ * S.Φ.ρ.ρ₁ n) := mul_le_mul_of_nonneg_left hςσ hM₀.le
      _ = M * σ * S.Φ.ρ.ρ₁ n := (mul_assoc _ _ _).symm
      _ ≤ m := hle hρ₁ hMσ (by linarith only [hQ, hc])
  have hςm : ς ≤ m := (le_mul_of_one_le_left hς₀ C.one_le_cast_M).trans hMς
  have htς : t ≤ ς := by linarith only [hς, hτ₀', htΛ₀, hβ₀, hβ₀']
  -- the domains
  obtain ⟨-, hY₂, hY₃, hY₄, hu₂, hu₃, -⟩ := (S.isPieceGeometry (hR n hn)).outerStageDomains (D := D) (hP.stage D hD).1
  have hY₂₀ : D.Y₂.Nonempty := by
    obtain ⟨d', hd'⟩ := hP.nonempty
    obtain ⟨x, hx⟩ : ((C.pi n S.t.1.label.ord_le).unionSites (Cubes.pieceBase (fun X : S.ξ.treated ↦ X.val) S.A.D)).Nonempty := CubeGrid.unionSites_nonempty.2 ⟨d', Cubes.subset_pieceBase hd'⟩
    have hx₁ : x ∈ S.A.Y₁ := by
      rw [S.hY₁]
      exact CubeGrid.subset_enlargeSites _ 1 _ hx
    exact CubeGrid.unionSites_nonempty.1 ⟨x, hY₂ hx₁⟩
  have hsub {U V : Finset (C.pi n S.t.1.label.ord_le).Idx} (h : (C.pi n S.t.1.label.ord_le).enlargeSites 1 ((C.pi n S.t.1.label.ord_le).unionSites U) ⊆ (C.pi n S.t.1.label.ord_le).unionSites V) : U ⊆ V :=
    CubeGrid.unionSites_subset_unionSites.1 (((C.pi n S.t.1.label.ord_le).subset_enlargeSites 1 _).trans h)
  have hY₂₃ : D.Y₂ ⊆ D.Y₃ := hsub hY₃
  have hY₃p : D.Y₃ ⊆ Yp := (hP.stage D hD).2 ▸ hsub hY₄
  have hdom : S.t.1.label.AreConfigDomains S.ξ.treated S.t.1.label.linkSupport D.Y₂ D.Y₃ := ⟨⟨hY₂₀, hu₂⟩, ⟨hY₂₀.mono hY₂₃, hu₃⟩, hY₃, rfl⟩
  have huse : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
    rw [S.h𝔫]
    exact S.hmin.usesMinimiserConstants B.hr B.hG
  have hr𝔫 : S.A.𝔫.cubeTest.r = B.r := by rw [huse.cubeTest_eq]; rfl
  -- the gauge field as an argument of both links
  have hI₀ : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem : S.IsMember .strict Cb 𝒟 Yp fc (Pz (((0 : ℝ) : ℂ) * Complex.I)) (Fz (((0 : ℝ) : ℂ) * Complex.I)) := hP.isMember hc.le hcρ hI₀
  have hbox : S.t.1.label.IsBoxArgument (S.op n) S.ξ.treated S.A.𝔫 S.A.R B.hr K.c₉ K.B₈ (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ (ν K.sizeFree).C₃ ε D.Y₃ (S.A.centre.chainOf S.ξ.treated fc).base
      (Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ RetainedSmallField.fineSet S.Φ.D₀.toSeqDom (Pz (((0 : ℝ) : ℂ) * Complex.I)).X) (Fz (((0 : ℝ) : ℂ) * Complex.I)).A)) S.A.centre.box :=
    (hmem.isBoxArgument (C₃ := (ν K.sizeFree).C₃) (ε := ε) (Y₃ := D.Y₃) (zero_le_one.trans (ν K.sizeFree).one_le.1) hCb₃ hCbα hεe hreg hY₃p rfl).1
  obtain ⟨M₀, e₃, e₄, hM₀'⟩ : ∃ M₀ : S.LinkMaps, M₀.Zr = Zr ∧ M₀.Zr₂ = Zr₂ ∧ S.IsLinkMaps fc D (ν K.sizeFree) (Cb * S.Φ.ρ.ρ₁ n) t tΛ M₀ := hmaps n S 𝒟 Yp fc hP.toIsArgumentChain D hD Zr Zr₂ t tΛ hrad (htς.trans (hςm.trans hmϑ)) htΛ₀ hZ hZ₂
  subst e₃ e₄
  rw [← hεe] at hM₀'
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : FlowBase N C.toScales, B₀ = ⟨(S.A.centre.chainOf S.ξ.treated fc).base.toConfig, 0, gc₀⟩ := ⟨_, rfl⟩
  obtain ⟨k₁, k₂⟩ := HA S.hCL (𝔫 := S.A.𝔫) (ℓ := S.t.1.label) (P := S.op n) (𝒳 := S.ξ.treated) (h𝒳 := S.A.h𝒳) (hL := S.A.hL) (R := S.A.R) (s := S.A.size) (ν := K.ν) (Y := D.Y₃) (Y₂ := D.Y₂) (z := S.A.centre.box) (Zr := M₀.Zr) (Zr₂ := M₀.Zr₂) (Z := S.A.centre.chainOf S.ξ.treated fc)
    (c₉ := K.c₉) (B₈ := K.B₈) (ρ := B.Kd.trivialRadius B.Kₘ.a₁v) (B₆ := B.Kd.B₆) (C₃ := (ν K.sizeFree).C₃) (t := t) (τ₀ := τ₀) (tΛ := tΛ) (ε := ε) (ϑ₁ := (ν K.sizeFree).ϑ₁) (ϑ := β) (e₃ := β') (ς := ς) (g := gc₀) (g₂ := gc₂) (k₃ := M₀.firstGauge D B₀ 0 (S.A.centre.chainOf S.ξ.treated fc).arguments.form₃)
    hr𝔫 (htς.trans (hςm.trans hmc)) hτ₀' hε₀.le hY₂₃ hZ hZ₂ hgc₀ hgc₂ hbox (ν K.sizeFree).pos.1.le (by linarith only [hς, htΛ₀, hβ₀, hβ', hςm, hmϑ]) hς₀ hς.ge
  rw [← hB₀] at k₁ k₂
  obtain ⟨m₃, m₂', hsrc, hm₃, hm₂, -, hle₂⟩ := k₂.exists_le
  have hout : S.A.h𝒳.IsFirstOutput S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ D.Y₂ S.A.centre.box M₀.Zr (S.A.centre.chainOf S.ξ.treated fc) S.t.1.label.linkSupport K.m.Cfl K.m.Cl (6400 * K.B₈ * (C.M : ℝ) ^ 7 * ε) (ν K.sizeFree).K₁ ((ν K.sizeFree).C₂₄ * (C.M : ℝ) ^ 7 * ε) τ₀ ς B₀ 0 (S.A.centre.chainOf S.ξ.treated fc).arguments M₀.h₀
      (M₀.firstForm B₀ 0 (S.A.centre.chainOf S.ξ.treated fc).arguments.form₃) (M₀.firstGauge D B₀ 0 (S.A.centre.chainOf S.ξ.treated fc).arguments.form₃) := hM₀'.firstOutput τ₀ ς B₀ 0 0 (S.A.centre.chainOf S.ξ.treated fc).arguments k₁ k₂.cutReference_eq m₃ hm₃ hsrc (by linarith only [hle₂, hm₂, ht₀, htΛ₀, hβ₀, hβ']) (hςm.trans hmϑ)
  rw [← hβ] at hout
  -- the minimiser and the polydisc of the centre
  have hmin : (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).D'.MinimiserHyp S.A.𝔫.cubeTest.hr (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).Y S.A.𝔫.cubeTest.hG B.Kₘ.a₀v B.Kₘ.a₁v B.Kₘ.B₃ := B.hKₘ.minimiserHyp_firstSetting huse hMc S.A.h𝒳 S.A.hL D.Y₃
  rw [← K.hν.1, ← K.hν.2.1] at hmin
  have hZr : (S.A.centre.chainOf S.ξ.treated fc).radius = B.Kd.Cd * K.nb.ε := K.hKd ▸ (hP.centre D hD).centre₃.radius_eq
  have hZb : (S.A.centre.chainOf S.ξ.treated fc).bound = B.Kd.B₆ := K.hKd ▸ (hP.centre D hD).centre₃.bound_eq
  have hZb₀ : 0 ≤ B.Kd.B₆ := hZb ▸ hZ.bound_eq ▸ K.hν.2.2.2.1
  have hεn : 0 < K.nb.ε := K.hε.1
  have hrC : r₀ ≤ (AreSmallOld.exists_isLinkCentre_of_isFirstOutput (G := G) B.hr B.hG B.L).choose := hr₀.trans_le hr₁
  have d₁ : B.Kd.Cd * K.nb.ε ≤ (|B.Kd.Cd| + 1) * K.nb.ε := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) hεn.le
  have d₂ : 0 ≤ (|B.Kd.Cd| + 1) * K.nb.ε := by positivity
  have d₃ : 0 ≤ |B.Kd.B₆| * ((|B.Kd.Cd| + 1) * K.nb.ε) := by positivity
  have d₄ : B.Kd.B₆ * (B.Kd.Cd * K.nb.ε) ≤ |B.Kd.B₆| * ((|B.Kd.Cd| + 1) * K.nb.ε) := (mul_le_mul_of_nonneg_left d₁ hZb₀).trans (mul_le_mul_of_nonneg_right (le_abs_self _) d₂)
  have d₅ : |B.Kd.B₆| * ((|B.Kd.Cd| + 1) * K.nb.ε) + (|B.Kd.Cd| + 1) * K.nb.ε ≤ r₀ := by
    refine (le_of_eq ?_).trans hεd
    rw [hd]
    ring
  have hpoly : (S.A.centre.chainOf S.ξ.treated fc).HasSmallPolydisc K.ν.a₀v (AreSmallOld.exists_isLinkCentre_of_isFirstOutput (G := G) B.hr B.hG B.L).choose := by
    refine ⟨(K.hν.1.trans_le B.ha₀'').trans hr₁, ?_, ?_⟩
    · rw [hZr]
      linarith only [d₁, d₃, d₅, hrC]
    · rw [hZr, hZb]
      linarith only [d₂, d₄, d₅, hrC]
  have hlink : (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).IsLinkCentre S.A.𝔫.cubeTest.hr S.A.𝔫.cubeTest.hG K.ν (ϑ K)
      (SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X (S.A.centre.chainOf S.ξ.treated fc).base)
      (S.A.h𝒳.secondReference S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) M₀.h₀ M₀.v) (S.A.h𝒳.secondLink S.A.𝔫.toBoundaryParams S.A.hL (S.A.centre.chainOf S.ξ.treated fc)) := HC' K S.hCL C.two_le_mT (𝔫 := S.A.𝔫) (R := S.A.R) (s := S.A.size) (ν := K.ν) (Y := D.Y₃) (Y₂ := D.Y₂) (z := S.A.centre.box) (Zr := M₀.Zr) (Zr₂ := M₀.Zr₂) (Z := S.A.centre.chainOf S.ξ.treated fc) (Wp := S.t.1.label.linkSupport) (B₃ := B.Kₘ.B₃)
    hr𝔫 S.one_le S.lt hdom hmin (K.hν.1 ▸ B.Kₘ.a₀v_pos.le) (hZb ▸ hZb₀) hpoly hZ hZ₂ hout hM₀'.boxes hM₀'.hole hβ₀ ht₀ hτ₀' htΛ₀ (by linarith only [hς, ht₀, hτ₀', htΛ₀, hβ₀']) htς (by linarith only [hς, ht₀, htΛ₀, hβ₀, hβ₀']) (by linarith only [hς, ht₀, hτ₀', hβ₀, hβ₀']) (hMς.trans hm₄)
  have hmemG (x : Site C.size) : S.A.h𝒳.secondReference S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) M₀.h₀ M₀.v x ∈ G.carrier := AreSmallOld.secondReference_mem hM₀'.boxes.gauge_mem x
  exact ⟨fun x ↦ ⟨_, hmemG x⟩, hlink, (S.A.h𝒳.plainBoxGauges S.A.hL S.A.𝔫.toBoundaryParams (Y₃ := D.Y₃) (Y₂ := D.Y₂) hu₃ hY₂₃ (h₀ := M₀.h₀) hout.transform_eq_one M₀.v).2⟩

end CoreLean.WilsonLoop

end
