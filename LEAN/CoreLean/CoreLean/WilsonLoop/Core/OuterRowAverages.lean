module

public import CoreLean.WilsonLoop.Core.OperationPointCharts
public import CoreLean.WilsonLoop.Core.OuterBoundaryRows
public import CoreLean.WilsonLoop.Core.OuterSurfaceData

/-!
# The averages of the second and the third configuration are the data of their links

Core, the proof of `prop:third-configuration`: for small couplings both links of an operation are defined on the disc, and on the bonds of the layers the averages of the configurations are the data of the links, which are near data in the group.

* `forSmall_labelProfile_le`: the profile of the layers of the label at two sites at a distance of at most two units.
* `forSmall_averages_eq`: the averages of the second and of the third configuration.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label Cubes Blocks Lattices SeqDom AverageHolo Finset

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

open OperationFamily

/-- **The profile of the layers of the label at neighbouring sites** (Core, `eq:excess-profile`): two units of the layer of one of the two sites change `2^{-(n-m)}ρ_{0,m}` by at most a factor which depends on `L` only. -/
theorem forSmall_labelProfile_le (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ C _} S ↦
    ∀ x z : Site C.size, dinf x z ≤ 2 * C.L ^ S.ℓ.toDomainSeq.toDomSeq.sc x ∨ dinf z x ≤ 2 * C.L ^ S.ℓ.toDomainSeq.toDomSeq.sc z → S.labelProfile z ≤ Real.exp (4 * 2 * B.L) * 4 * S.labelProfile x := by
  refine (forSmall_radiusKernel B).mono fun {_ _ _ _ _ _ C _} S hker x z hxz ↦ ?_
  have hCL : C.L = B.L := S.hCL
  have hsc (x : Site C.size) : S.ℓ.toDomainSeq.toDomSeq.sc x ≤ S.n := S.ℓ.sc_le x
  have hlog : Real.log 4 ≤ 1 * ((27 : ℕ) * (C.L : ℝ) ^ C.eM) := by
    have h₁ : Real.log 4 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have h₂ : (1 : ℝ) ≤ (C.L : ℝ) ^ C.eM := one_le_pow₀ (by exact_mod_cast C.L_pos)
    have h₃ : ((27 : ℕ) : ℝ) = 27 := by norm_num
    rw [h₃]
    linarith only [h₁, h₂]
  have hRM : (2 + 1) * C.L ≤ 27 * C.L ^ C.eM := Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _)
  have hd : S.ℓ.toDomainSeq.siteDist x z ≤ 4 * (2 : ℕ) * (C.L : ℝ) := by
    rcases hxz with hxz | hxz
    · exact DomainSeq.siteDist_le_of_dinf_le S.ℓ.toDomainSeq (c := 2) hRM hxz
    · rw [DomainSeq.siteDist_comm]
      exact DomainSeq.siteDist_le_of_dinf_le S.ℓ.toDomainSeq (c := 2) hRM hxz
  have h := hker S.ℓ.toDomainSeq zero_le_one hlog x z (hsc x) (hsc z) _ hd
  have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (1 * (4 * (2 : ℕ) * (C.L : ℝ)))).le
  rw [← mul_assoc, ← Real.exp_add, show 1 * (4 * (2 : ℕ) * (C.L : ℝ)) + -1 * (4 * (2 : ℕ) * (C.L : ℝ)) = 0 by ring, Real.exp_zero, one_mul] at h'
  refine h'.trans (le_of_eq ?_)
  rw [hCL, one_mul, Nat.cast_ofNat, mul_assoc (Real.exp _) 4]
  rfl

/-- **The averages of the second and the third configuration at a point** (Core, `prop:third-configuration`, `prop:chain-excess`): the statement of `forSmall_averages_eq` at every point whose links are close to the real centre, so at the members and at the centre. -/
theorem forSmall_averages_eq_point [ConnectedSpace G.carrier] (B : OperationBase G) : ∃ ϑ : OperationConstants G B → ℝ, (∀ K, 0 < ϑ K) ∧ ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ ∀ (L : S.SecondLink) (V : S.PointValues), L.IsPoint V → V.IsClose (ϑ K) →
    (∀ i (hi : i ≤ C.k), ∀ b ∈ S.seq.layerBonds i hi, b ∈ C.bondsWithin i hi S.outerSites →
      C.complexAverages V.config₁ i b.1 b.2 = S.ℓ.toDomainSeq.linkData (S.centre.pairLabelData S.ops S.ξ.treated V.args S.D.Y₁) V.args.form₁ V.config₂ i b.1 b.2 ∧
        ∃ V₁ ∈ G.carrier, ∃ X ∈ G.lieC, ‖X‖ ≤ 1 / 100000 ∧ S.ℓ.toDomainSeq.linkData (S.centre.pairLabelData S.ops S.ξ.treated V.args S.D.Y₁) V.args.form₁ V.config₂ i b.1 b.2 = expU (Complex.I • X) * V₁) ∧
      ∀ i (hi : i ≤ C.k), ∀ b ∈ (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.Y₂).layerBonds i hi, b ∈ C.bondsWithin i hi S.outerSites →
        C.complexAverages V.config₂ i b.1 b.2 = outerSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams].linkData (S.ℓ.pairCutData S.ops S.ξ.treated V.args.cutReference V.args.config) V.args.form₂
          (S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.Y₃ S.centre V.args) i b.1 b.2 ∧
        C.complexAverages V.config₂ i b.1 b.2 ∈ G.complexified ⊔ G.carrier ∧ ∀ X, ‖Ad (C.complexAverages V.config₂ i b.1 b.2) X‖ ≤ 2 * ‖X‖ := by
  obtain ⟨c₂, ϱ₂, hc₂, Hdef⟩ := HasSupportMovedMinimiser.exists_isCentredMinimiserDefined_thirdLink (hr := B.hr) (hG := B.hG) (Kd := B.Kd) B.moved B.hKₘ
  obtain ⟨c₅, hc₅, Hav⟩ := B.hKₘ.exists_averages_config_eq
  have hCd : 0 < B.Kd.Cd := zero_lt_one.trans_le B.Kd.one_le_Cd
  have hB₆ : 0 ≤ B.Kd.B₆ := B.Kd.B₆_nonneg
  obtain ⟨c₀, hc₀, hc₀₂, hc₀₃, hc₀₄⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ c₂ ∧ c₀ ≤ c₅ / B.Kd.Cd ∧ c₀ ≤ c₅ / (B.Kd.B₆ * B.Kd.Cd + 1) :=
    ⟨min c₂ (min (c₅ / B.Kd.Cd) (c₅ / (B.Kd.B₆ * B.Kd.Cd + 1))), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨fun K ↦ min K.nb.ε (1 / 100000), fun K ↦ lt_min K.hε.1 (by norm_num), (forSmall_constants B ϱ₂ hc₀).mono ?_⟩
  intro K T f c' ϖ' a C n S ⟨hMc, hϱ, hεc₀⟩ L V hpt hcl
  have O := hpt.output
  have hS : S.A.𝔫.MinimiserSetting B.Kₘ B.hr B.hG K.eMc := S.minimiserSetting hMc
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hpst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  obtain ⟨hD₁, hD₁₂, -⟩ := hg.outerStageDomains (D := S.D) hpst
  obtain ⟨-, he₁, hgr⟩ := hg.outerStageCollars S.hY₁ (D := S.D) hpst
  have hY₁ : ∃ hg, (C.grid (S.A.𝔫.toBoundaryParams.eMc + 1) hg).IsUnion S.D.Y₁ := by
    rw [hD₁]
    exact ⟨he₁, hgr⟩
  have hY₁₂ : S.D.Y₁ ⊆ S.Y₂ := hD₁.le.trans hD₁₂
  have hY₂ : (C.pi S.n S.ℓ.ord_le).IsUnion S.Y₂ := CubeGrid.isUnion_unionSites S.D.Y₂
  obtain ⟨-, -, -, hreg₂, hcen₂, hreg₁, hcen₁⟩ := (S.hcentre S.D S.hD).1
  rw [K.hKd] at hcen₁ hcen₂
  -- the bounds of the centre
  have hε₀ : 0 < K.nb.ε := K.hε.1
  have hrad : B.Kd.Cd * K.nb.ε ≤ c₅ := by
    have h := hεc₀.trans hc₀₃
    rwa [le_div_iff₀ hCd, mul_comm] at h
  have hrad' : B.Kd.B₆ * (B.Kd.Cd * K.nb.ε) ≤ c₅ := by
    have h := hεc₀.trans hc₀₄
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h, hε₀]
  have hr₂ : S.centre.radius = B.Kd.Cd * K.nb.ε := hcen₂.radius_eq
  have hb₂ : S.centre.bound = B.Kd.B₆ := hcen₂.bound_eq
  obtain ⟨e₂, e₁⟩ := Hav hMc S.A.hL hS (hS.a₀v_eq.trans_le B.ha₀') S.A.h𝒳 (Y₁ := S.D.Y₁) (Y₂ := S.Y₂) hY₁ hY₂ (Y₃ := S.Y₃) (Z := S.centre) (hB₆.trans_eq hb₂.symm) (hr₂.trans_le hrad) (by rw [hb₂, hr₂]; exact hrad') (A := V.args)
  -- the links are defined
  have hch' := (hcl.mono (min_le_left _ _)).third
  have hch₁' := (hcl.mono (min_le_right _ _)).third
  have hch₂' := (hcl.mono (min_le_right _ _)).second
  have hdef₁ := Hdef hMc hϱ S.A.hL hS S.A.h𝒳 hY₁ hε₀.le (hεc₀.trans hc₀₂) hreg₁ hcen₁ hch'
  have ha₀ : K.ν.a₀v = S.A.𝔫.cubeTest.a₀v := K.hν.1.trans hS.a₀v_eq.symm
  have hdef₂ : (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.Y₂).IsCentredMinimiserDefined S.A.𝔫.cubeTest.hG (S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)) S.A.𝔫.cubeTest.a₀v (S.A.h𝒳.secondLink S.A.𝔫.toBoundaryParams S.A.hL S.centre)
      (outerSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams].linkData (S.ℓ.pairCutData S.ops S.ξ.treated V.args.cutReference V.args.config) V.args.form₂ (S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.Y₃ S.centre V.args)) := by
    rw [← ha₀]
    exact O.secondConfig.isDefined
  have hW₁ : S.outerSites ⊆ S.sites := fun x hx ↦ mem_inter.2 ⟨(mem_inter.1 hx).1, (mem_inter.1 (mem_inter.1 hx).2).2⟩
  have hW₂ : S.outerSites ⊆ S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport) := inter_subset_inter_right hY₁₂
  refine ⟨fun i hi b hb hbW ↦ ⟨e₁ hdef₁ i hi b hb (Scales.bondsWithin_mono hW₁ hbW), ?_⟩, fun i hi b hb hbW ↦ ?_⟩
  · obtain ⟨X, hX, hXn, e⟩ := hch₁' i hi b (mem_inter.2 ⟨hb, Scales.bondsWithin_mono hW₁ hbW⟩)
    exact ⟨S.link.data.toComplex i b.1 b.2, (S.link.data i b.1 b.2).2, X, hX, hXn, e⟩
  · have hbW' := Scales.bondsWithin_mono hW₂ hbW
    obtain ⟨X, hX, hXn, e⟩ := hch₂' i hi b (mem_inter.2 ⟨hb, hbW'⟩)
    have e' := e₂ hdef₂ i hi b hb hbW'
    have hV : ((S.A.h𝒳.secondLink S.A.𝔫.toBoundaryParams S.A.hL S.centre).data.toComplex i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) ∈ G.carrier := ((S.A.h𝒳.secondLink S.A.𝔫.toBoundaryParams S.A.hL S.centre).data i b.1 b.2).2
    refine ⟨e', ?_⟩
    rw [e', e]
    exact ⟨mul_mem (Subgroup.mem_sup_left (expU_mem_complexified B.hG hX)) (Subgroup.mem_sup_right hV), norm_Ad_expU_mul_le (hXn.trans (by norm_num)) (G.unitary _ hV)⟩

/-- **The averages of the second and the third configuration** (Core, the proof of `prop:third-configuration`): for small couplings and at every point of the segment the averages of the third configuration on the bonds of the layers of the third link are the data of this link, and those of the second configuration are the data of the second
link. Both are `e^{iX}V` with `V` in `G` and a small `X` in `𝔤^c`; so the averages of the second configuration lie in the group generated by `G^c` and `G`, and their adjoint action at most doubles the norm. -/
theorem forSmall_averages_eq [ConnectedSpace G.carrier] (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ C _} S ↦ S.ThirdLink → ∀ y ∈ Set.Icc (-1 : ℝ) 1,
    (∀ i (hi : i ≤ C.k), ∀ b ∈ S.seq.layerBonds i hi, b ∈ C.bondsWithin i hi S.outerSites →
      C.complexAverages (S.config₁ (y * Complex.I)) i b.1 b.2 = S.ℓ.toDomainSeq.linkData (S.centre.pairLabelData S.ops S.ξ.treated (S.args (y * Complex.I)) S.D.Y₁) (S.args (y * Complex.I)).form₁ (S.config₂ (y * Complex.I)) i b.1 b.2 ∧
        ∃ V ∈ G.carrier, ∃ X ∈ G.lieC, ‖X‖ ≤ 1 / 100000 ∧ S.ℓ.toDomainSeq.linkData (S.centre.pairLabelData S.ops S.ξ.treated (S.args (y * Complex.I)) S.D.Y₁) (S.args (y * Complex.I)).form₁ (S.config₂ (y * Complex.I)) i b.1 b.2 = expU (Complex.I • X) * V) ∧
      ∀ i (hi : i ≤ C.k), ∀ b ∈ (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.Y₂).layerBonds i hi, b ∈ C.bondsWithin i hi S.outerSites →
        C.complexAverages (S.config₂ (y * Complex.I)) i b.1 b.2 = outerSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams].linkData (S.ℓ.pairCutData S.ops S.ξ.treated (S.args (y * Complex.I)).cutReference (S.args (y * Complex.I)).config) (S.args (y * Complex.I)).form₂
          (S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.Y₃ S.centre (S.args (y * Complex.I))) i b.1 b.2 ∧
        C.complexAverages (S.config₂ (y * Complex.I)) i b.1 b.2 ∈ G.complexified ⊔ G.carrier ∧ ∀ X, ‖Ad (C.complexAverages (S.config₂ (y * Complex.I)) i b.1 b.2) X‖ ≤ 2 * ‖X‖ := by
  obtain ⟨ϑ, hϑ, H⟩ := forSmall_averages_eq_point B
  refine (H.and (forSmall_isClose_member B hϑ)).mono ?_
  intro K T f c' ϖ' a C n S ⟨H, hC⟩ L y hy
  exact H L.toSecondLink (L.toSecondLink.member (y * Complex.I)) (L.toSecondLink.isPoint_member hy) (hC L y hy)

end CoreLean.WilsonLoop

end
