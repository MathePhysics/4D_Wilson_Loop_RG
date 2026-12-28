module

public import CoreLean.LACubeB
public import CoreLean.WilsonLoop.Core.DerivedIndependence
public import CoreLean.WilsonLoop.Core.PairGridGood
public import CoreLean.WilsonLoop.Core.PairBoxCells
public import CoreLean.WilsonLoop.Core.PairQuadAdmissible

@[expose] public section

/-!
# Upstream's space of pairs and ours

For the closed union of the cells of a set `X` of fine sites, every pair of upstream's space `𝔘^c_j` of `def:pair-space` of the Core
(`RetainedSmallField.pairSpace`, on the sets of the continuum torus of a sequence of domains), read on the bonds of `X`, lies in ours
(`WilsonLoop.pairSpace`), in the range of the constants of the derived configurations. The conditions on the configuration are
`PairSpaceRep.isPairSpaceConfigRep` (`Core/PairSpaceUpstreamBridge.lean`); this file adds the condition on the second entry and the condition (iv). Conversely our pairs lie in
upstream's space.

## Main statements

* `CoreLean.WilsonLoop.exists_mem_pairSpace_of_upstream`: the pairs of upstream's space are pairs of ours.
* `CoreLean.WilsonLoop.exists_pairOnEquiv_mem_pairSpace`: our pairs are pairs of upstream's space.
* `CoreLean.WilsonLoop.hasDivergenceSize_of_isOfSize`: a second entry of the size `γ` in the sense of upstream is one in our sense.

## References

* Core `def:pair-space`, `def:local-divergence-form`.
-/

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices SeqDom SequenceAverages RetainedSmallField Transports LatticePaths SupportCont

variable {N : ℕ}

/-- The values and the differences of forms transported back along an equality of the sizes. -/
private theorem SecondEntryForms.cast_symm_apply {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n') (F : SecondEntryForms N n') :
    (∀ μ ν x, (F.cast h.symm).K μ ν x = F.K μ ν (x.cast h)) ∧ (∀ x, (F.cast h.symm).ψ x = F.ψ (x.cast h)) ∧
      (∀ μ x, (F.cast h.symm).p μ x = F.p μ (x.cast h)) ∧
      (∀ (a : ℂ) (U : Config N n) μ x, Ds2 a U (F.cast h.symm).K μ x = Ds2 a (U.cast h) F.K μ (x.cast h)) ∧
      ∀ (a : ℂ) (U : Config N n) μ x, D0 a U (F.cast h.symm).ψ μ x = D0 a (U.cast h) F.ψ μ (x.cast h) := by
  subst h
  exact ⟨fun _ _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- **A second entry of the size `γ` at the scale `j` on the closed union of the cells of `X` is one on `X`** (Core, `def:local-divergence-form`): the
forms `K`, `ψ`, `p` of upstream, with the components `K_{μμ}` replaced by `0`, which no condition reads. -/
theorem hasDivergenceSize_of_isOfSize {G : GaugeGroup N} {hG : G.LieInput} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)
    {X : Finset (Site S.size)} {V : Config N S.size} {j : ℕ} {βd γ : ℝ} {J : XBonds D.toSeqDom (S.toTorus X) → Matrix (Fin N) (Fin N) ℂ}
    (h : IsOfSize D.toSeqDom hG βd (S.toTorus X) (V.cast D.size_eq_N0) j γ (formValue D.toSeqDom (S.toTorus X) J)) :
    HasDivergenceSize G S V X j βd γ fun b ↦ J (bondsInEquivOfEq (D.ef_preimage_toTorus X) b) := by
  classical
  obtain ⟨hγ, K, ψ, p, hF⟩ := h
  have hX := D.ef_preimage_toTorus X
  set F₀ : SecondEntryForms N (SequenceAverages.N0 D.toSeqDom) := ⟨fun μ ν x ↦ if μ = ν then 0 else K μ ν x, ψ, p⟩ with hF₀
  obtain ⟨eK, eψ, ep, eD, e0⟩ := SecondEntryForms.cast_symm_apply D.size_eq_N0 F₀
  have hsp : ∀ i, sp D.toSeqDom.L D.toSeqDom.k i = S.spacing i := D.sp_toSeqDom
  have hs : 0 < S.spacing j := S.spacing_pos j
  have hDs : ∀ (a : ℂ) (U : Config N (SequenceAverages.N0 D.toSeqDom)) μ x, Ds2 a U F₀.K μ x = Ds2 a U K μ x := by
    intro a U μ x
    refine sum_congr rfl fun ν _ ↦ ?_
    by_cases hν : ν = μ
    · rw [ite_eq_right (not_not.2 hν), ite_eq_right (not_not.2 hν)]
    · have h1 : F₀.K ν μ = K ν μ := funext fun x ↦ ite_eq_right hν
      rw [h1]
  refine ⟨F₀.cast D.size_eq_N0.symm, ⟨fun x μ ν hp ↦ ?_, fun x μ ν hp ↦ ?_, fun x hx ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_⟩,
    ⟨fun x _ μ ν hp ↦ ?_, ?_, fun x _ hx ↦ ?_, ?_, fun b hb _ ↦ ?_⟩⟩
  · rw [eK]
    by_cases hμν : μ = ν
    · rw [show F₀.K μ ν (x.cast D.size_eq_N0) = 0 from ite_eq_left hμν]
      exact GaugeGroup.lie_subset_lieC G.zero_mem_lie
    · rw [show F₀.K μ ν (x.cast D.size_eq_N0) = K μ ν (x.cast D.size_eq_N0) from ite_eq_right hμν]
      exact hF.K_mem μ ν _ hμν ((plaqIn_fineSet_cast_iff hX).2 hp)
  · rw [eK, eK]
    by_cases hμν : μ = ν
    · rw [show F₀.K μ ν (x.cast D.size_eq_N0) = 0 from ite_eq_left hμν, show F₀.K ν μ (x.cast D.size_eq_N0) = 0 from ite_eq_left hμν.symm, neg_zero]
    · rw [show F₀.K μ ν (x.cast D.size_eq_N0) = K μ ν (x.cast D.size_eq_N0) from ite_eq_right hμν,
        show F₀.K ν μ (x.cast D.size_eq_N0) = K ν μ (x.cast D.size_eq_N0) from ite_eq_right (Ne.symm hμν)]
      exact hF.K_skew μ ν _ hμν ((plaqIn_fineSet_cast_iff hX).2 hp)
  · rw [eψ]
    exact hF.ψ_mem _ ((Set.ext_iff.1 hX _).2 (Site.cast_mem_image_cast.2 hx))
  · rw [ep]
    exact hF.p_mem _ _ (isInteriorBond_fineSet_cast hX hb)
  · have h1 := hF.eq b.1 _ (isInteriorBond_fineSet_cast hX hb)
    rw [formValue_apply_cast hX, dite_eq_left (innerBondsIn_subset_bondsIn X hb)] at h1
    rw [eD, e0, ep, hDs, ← D.a0_toSeqDom]
    exact h1
  · rw [eK, ← hsp]
    by_cases hμν : μ = ν
    · rw [show F₀.K μ ν (x.cast D.size_eq_N0) = 0 from ite_eq_left hμν, norm_zero, mul_zero]
      exact hγ
    · rw [show F₀.K μ ν (x.cast D.size_eq_N0) = K μ ν (x.cast D.size_eq_N0) from ite_eq_right hμν]
      exact (mul_le_mul_of_nonneg_left (le_supOn (f := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 D.toSeqDom) ↦ ‖K q.1 q.2.1 q.2.2‖)
        (a := (μ, ν, x.cast D.size_eq_N0)) ⟨hμν, (plaqIn_fineSet_cast_iff hX).2 hp⟩) (sq_nonneg _)).trans hF.K_sup
  · have hcell : (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2) = fun i ↦ ((squareOffsets i.1 i.2 : Finset (Fin 4 → ℤ)) : Set (Fin 4 → ℤ)) := by
      funext i
      ext z
      simp [plaqCell, squareOffsets]
    have h1 := hF.K_holder
    rw [hsp, ← le_div_iff₀' (pow_pos hs 2)] at h1
    rw [hcell]
    refine holderBoundOn_of_holderNormOn_le D (fun i : Fin 4 × Fin 4 ↦ squareOffsets_nonempty i.1 i.2) (div_nonneg hγ (sq_nonneg _))
      (P := fun q x x' ↦ q.1 ≠ q.2 ∧ pairBox D.toSeqDom (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ S.toTorus X)
      (fun q ↦ q.1 ≠ q.2) (fun q x x' hq hx ↦ ⟨hq, hx⟩) ?_ fun q hq ↦ funext fun x ↦ (eK _ _ _).trans (ite_eq_left (not_not.1 hq))
    refine (holderNormOn_le_iff (div_nonneg hγ (sq_nonneg _))).2 fun q x x' π hP hne hd hπ ↦ ?_
    have h2 := (holderNormOn_le_iff (div_nonneg hγ (sq_nonneg _))).1 h1 q x x' π hP hne hd hπ
    have h3 : ∀ y, (F₀.cast D.size_eq_N0.symm).K q.1 q.2 (y.cast D.size_eq_N0.symm) = K q.1 q.2 y := fun y ↦ by
      rw [eK, Site.cast_cast_symm]
      exact ite_eq_right hP.1
    rw [h3, h3]
    exact h2
  · rw [eψ, ← hsp]
    exact (mul_le_mul_of_nonneg_left (le_supOn (f := fun y : Site (SequenceAverages.N0 D.toSeqDom) ↦ ‖ψ y‖) (a := x.cast D.size_eq_N0)
      ((Set.ext_iff.1 hX _).2 (Site.cast_mem_image_cast.2 hx))) (sq_nonneg _)).trans hF.ψ_sup
  · have hcell : (fun _ : Unit ↦ siteCell) = fun _ ↦ ((siteOffsets : Finset (Fin 4 → ℤ)) : Set (Fin 4 → ℤ)) := by
      funext i
      ext z
      simp [siteCell, siteOffsets]
    have h1 := hF.ψ_holder
    rw [hsp, ← le_div_iff₀' (pow_pos hs 2)] at h1
    rw [hcell]
    refine holderBoundOn_of_holderNormOn_le D (fun _ : Unit ↦ siteOffsets_nonempty) (div_nonneg hγ (sq_nonneg _))
      (P := fun _ x x' ↦ pairBox D.toSeqDom siteOffsets siteOffsets_nonempty x x' ⊆ S.toTorus X)
      (fun _ ↦ True) (fun q x x' _ hx ↦ hx) ?_ fun q hq ↦ absurd trivial hq
    have h3 : (fun (_ : Unit) (y : Site (SequenceAverages.N0 D.toSeqDom)) ↦ (F₀.cast D.size_eq_N0.symm).ψ (y.cast D.size_eq_N0.symm)) = fun _ ↦ ψ :=
      funext fun _ ↦ funext fun y ↦ by rw [eψ, Site.cast_cast_symm]
    rw [h3]
    exact h1
  · rw [ep, ← hsp]
    exact (mul_le_mul_of_nonneg_left (le_supOn (f := fun q : Fin 4 × Site (SequenceAverages.N0 D.toSeqDom) ↦ ‖p q.1 q.2‖)
      (a := (b.1, b.2.cast D.size_eq_N0)) (isInteriorBond_fineSet_cast hX hb)) (pow_nonneg (by rw [hsp]; exact hs.le) 3)).trans hF.p_sup

/-- **The pairs of upstream's space `𝔘^c_j` are pairs of ours** (Core, `def:pair-space`): for the closed union of the cells of a set `X` of fine sites, a
pair of upstream's space of a sequence of domains, read on the bonds of `X`, lies in our space with the same radii, in the range of the constants of
`def:derived-minimiser` (`PairGridGood`) and for small radii. The condition (iv) of upstream is read on the sequence of domains, ours on the torus
(`DomainSeq.exists_derivedBounds_of`), and ours asks a chart (`exists_hasDerivedChart_of_hypotheses`). -/
theorem exists_mem_pairSpace_of_upstream [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    {h : ℕ} (hLh : R₀.L = 2 * h + 1) (hh : 1 ≤ h) (hpg : PairGridGood G hG hGc hconn h hh P₀) :
    ∃ cα : ℝ, 0 < cα ∧ ∀ {C' : CubeSystem} (P : PairSpaceParams N C' G) {he : C'.eM ≤ C'.mT} {R : ℕ} [NeZero R]
      (D : DomainSeq C'.toScales C'.eM he R), C'.L = R₀.L → P.setting.pair.P.SameNumbers P₀ →
      2 * (27 + C'.L) * C'.L ^ P.setting.pair.mc ≤ C'.L ^ C'.eM →
      ∀ {j : ℕ} {X : Finset (Site C'.size)} {α₀ α₁ γ₀ rG : ℝ}, 0 ≤ α₀ → 0 < α₁ → (C'.L : ℝ) ^ 2 * α₀ ≤ cα → (C'.L : ℝ) * α₁ ≤ cα → G.IsLogRadius rG →
        Real.exp (20 * C'.L * C'.M * P.Br * α₀) - 1 ≤ rG →
      ∀ q ∈ RetainedSmallField.pairSpace (P.setting.pair.transport D.toSeqDom rfl rfl P.setting.pair.mc_le) j (C'.toTorus X) α₀ α₁ γ₀,
        (pairOnEquiv (D.ef_preimage_toTorus X)).symm q ∈ pairSpace P j X α₀ α₁ γ₀ := by
  obtain ⟨-, -, -, hB⟩ := (DomainSeq.exists_derivedBounds_of G hG hGc hconn h hh).choose_spec.choose_spec.choose_spec
  obtain ⟨-, hch⟩ := (exists_hasDerivedChart_of_hypotheses G hG hGc hconn h hh).choose_spec
  obtain ⟨cα, hcα, hdev⟩ := RetainedUnit.rep_dev_lieC G hG hGc R₀ P₀ hP₀
  refine ⟨cα, hcα, ?_⟩
  intro C' P he R _ D hL hsame hM j X α₀ α₁ γ₀ rG hα₀ hα₁ hs₀ hs₁ hrG hexp q hq
  obtain ⟨U, A', hrep⟩ := hq
  have hX := D.ef_preimage_toTorus X
  set U' := SupportField.ofSupportedConfig hX U hrep.real_mem with hU'
  have hL' : C'.L = 2 * h + 1 := hL.trans hLh
  have hgood : P.setting.pair.P.Good := DerivedConstants.good_of_sameNumbers hL hsame hP₀
  have hMesh := P.setting.pair.L_mul_R₂_mul_le
  have hme : P.setting.pair.mc + 1 ≤ C'.eM := (Nat.le_succ _).trans P.setting.pair.mc_add_two_le
  have eU := supportedConfigValue_eq_cast hX U hrep.real_mem
  have eq' := pairConfig_eq_cast hX q
  have hcr := hrep.isPairSpaceConfigRep C' hrG hexp
  -- the condition (iv) on the torus
  have hder : DerivedBounds C'.seqDom P.setting.consts P.setting.eMc P.setting.pair.mc_le P.setting.pair.m₁_le j (C'.toTorus X) α₀
      ((U'.extend 1).toConfig.cast C'.size_eq_N0) (((pairOnEquiv hX).symm q).toConfig.cast C'.size_eq_N0) := by
    refine hB D (DomainSeq.torus C'.toScales C'.eM C'.eM_le_mT 1 0 (Nat.zero_le _)) hL' P.setting.pair.P hgood
      (hpg.bounds.same hsame hL) P.setting.pair.mc_le P.setting.pair.m₁_le hMesh P.setting.ten_mul_lt
      hme j (C'.toTorus X) α₀ (U'.extend 1).toConfig ((pairOnEquiv hX).symm q).toConfig ?_ ?_
    · intro m hmk Z hm1 hmj hZX hZ b
      have h1 := hdev D.toSeqDom (P.setting.pair.transport D.toSeqDom rfl rfl P.setting.pair.mc_le) hL hsame P.setting.layer_ϱb.ge hM hα₀ hα₁ hs₀ hs₁ hrep
        m hmk Z hm1 hmj hZX hZ b
      rw [eU, eq'] at h1
      exact h1
    · have h1 := hrep.derived
      rw [eU, eq'] at h1
      exact h1
  have hchart : ∀ m (hm1 : 1 ≤ m) (hmk : m ≤ C'.seqDom.k) (Z : Set (Tor (ellT C'.L C'.mT))),
      IsCubeUnion C'.seqDom (gridSide C'.seqDom (C'.seqDom.L ^ C'.seqDom.mM) (m - 1)) Z → ∀ V W : Config N (SequenceAverages.N0 C'.seqDom),
        DerivedHypotheses C'.seqDom P.setting.hG P.setting.consts P.setting.eMc m hmk P.setting.pair.mc_le P.setting.pair.m₁_le Z V W →
        HasDerivedChart C'.seqDom P.setting.consts P.setting.eMc m hmk P.setting.pair.mc_le P.setting.pair.m₁_le Z V W := by
    intro m hm1 hmk Z hZ V W hyp
    have hmT : P.setting.pair.mc + m ≤ C'.seqDom.mT + C'.seqDom.k := by have := P.setting.pair.mc_le; omega
    have hme' : P.setting.pair.mc + 1 ≤ C'.seqDom.mM := hme
    exact hch C'.seqDom (by change (C'.L - 1) / 2 = h; omega) P.setting.pair.P hgood
      (hpg.chart.same hsame hL) P.setting.pair.mc_le P.setting.pair.m₁_le hMesh
      (P.setting.layer_ϱb.symm.le.trans P.setting.pair.ϱb_le) P.setting.ten_mul_lt m hmk Z
      (minimal_support_collar C'.seqDom hm1 hmT hmk P.setting.pair.mc_le (isCubeUnion_gridSide_succ C'.seqDom hme' hm1 hmT hZ) hMesh) V W hyp
  refine ⟨U', Form1.cast D.size_eq_N0.symm (formValue D.toSeqDom (C'.toTorus X) A'), { hcr with J_mem := fun b ↦ hrep.second_mem _, size := ?_ }, ?_, hder⟩
  · refine hasDivergenceSize_of_isOfSize D (hG := P.setting.hG) (J := q.2) ?_
    rw [← eU]
    exact hrep.second_size
  · intro m hm1 hmj hmk Z hZX hZ
    obtain ⟨h1, h2, -⟩ := hder m hm1 hmj hmk Z hZX hZ
    exact ⟨hchart m hm1 hmk Z hZ _ _ h1, hchart m hm1 hmk Z hZ _ _ h2⟩

/-- **A representative of ours is one of upstream** (Core, `def:pair-space`): for a sequence of domains `D`, a representative of a pair on `X` satisfies the
conditions (i)–(iii) of upstream on the closed union of the cells of `X`; the condition (iv) is that for `D`. -/
theorem IsPairSpaceRep.pairSpaceRep [NeZero N] {G : GaugeGroup N} {C' : CubeSystem} (P : PairSpaceParams N C' G) {he : C'.eM ≤ C'.mT} {R : ℕ} [NeZero R]
    (D : DomainSeq C'.toScales C'.eM he R) {j : ℕ} {X : Finset (Site C'.size)} {α₀ α₁ γ₀ : ℝ} {q : PairOn N X} {U : SupportField G X}
    {A' : Form1 N C'.size} (hrep : IsPairSpaceRep C' G P.βd P.Br j α₀ α₁ γ₀ q U A') (hα₁ : 0 ≤ α₁) (hγ₀ : 0 ≤ γ₀)
    (hder : DerivedBounds D.toSeqDom P.setting.consts P.setting.eMc P.setting.pair.mc_le P.setting.pair.m₁_le j (C'.toTorus X) α₀
      ((U.extend 1).toConfig.cast D.size_eq_N0) (q.toConfig.cast D.size_eq_N0)) :
    PairSpaceRep (P.setting.pair.transport D.toSeqDom rfl rfl P.setting.pair.mc_le) j (C'.toTorus X) α₀ α₁ γ₀ (pairOnEquiv (D.ef_preimage_toTorus X) q)
      (U.toSupportedOfEq (D.ef_preimage_toTorus X)) (restrictForm D.toSeqDom (C'.toTorus X) (Form1.cast D.size_eq_N0 A')) := by
  have hX := D.ef_preimage_toTorus X
  have hUr := SupportField.supportedConfigValue_toSupportedOfEq hX U
  have hq : pairConfig D.toSeqDom (pairOnEquiv hX q) = q.toConfig.cast D.size_eq_N0 :=
    (pairConfig_eq_cast hX _).trans (by rw [Equiv.symm_apply_apply])
  have hcr := hrep.toIsPairSpaceConfigRep
  obtain ⟨F, hF, hFs⟩ := hrep.size
  refine
    { second_mem := fun b ↦ hrep.J_mem _
      rep := hcr.upstream_eq D
      real_mem := SupportField.toSupportedOfEq_mem hX U
      real_plaq := fun μ ν y hμν hy ↦ ?_
      real_boxes := fun B hB ↦ ?_
      form_mem := hcr.upstream_form_mem D
      form_sup := hcr.upstream_sup1On_le D hα₁
      form_grad := hUr ▸ hcr.upstream_supGradOn_le D hα₁
      plaq_bound := fun μ ν y hμν hy ↦ ?_
      second_size := ⟨hγ₀, _, _, _, hUr ▸ hF.divergenceFormsOn D P.setting.hG hFs hγ₀⟩
      derived := ?_ }
  · obtain ⟨x, rfl⟩ : ∃ x : Site C'.size, x.cast D.size_eq_N0 = y := ⟨y.cast D.size_eq_N0.symm, Site.cast_cast_symm _ y⟩
    have hx := (plaqIn_fineSet_cast_iff hX).1 hy
    have hle : hs ((plaq (U.extend 1).toConfig μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ α₀ * (C'.spacing 0 / C'.spacing j) ^ 2 := by
      rcases lt_or_gt_of_ne hμν with hlt | hlt
      · exact hcr.plaq_le (x, μ, ν) (mem_plaquettesIn.2 ⟨hlt, hx⟩)
      · rw [plaq_swap, BlockHolonomies.hs_inv_sub_one (plaq_mem_unitary (GField.isGaugeField_toConfig _) _ _ _)]
        exact hcr.plaq_le (x, ν, μ) (mem_plaquettesIn.2 ⟨hlt, plaqCorners_comm x μ ν ▸ hx⟩)
    rw [hUr, plaq_cast, D.a0_toSeqDom, D.sp_toSeqDom]
    exact hle
  · obtain ⟨v, A, h1, -, h3, h4, h5⟩ := hcr.boxGaugeG D hB
    rw [hUr]
    exact ⟨v, A, h1, h3, h4, h5⟩
  · obtain ⟨x, rfl⟩ : ∃ x : Site C'.size, x.cast D.size_eq_N0 = y := ⟨y.cast D.size_eq_N0.symm, Site.cast_cast_symm _ y⟩
    rw [hq, plaq_cast, D.a0_toSeqDom, D.sp_toSeqDom]
    exact hcr.plaq_pair_le x μ ν hμν ((plaqIn_fineSet_cast_iff hX).1 hy)
  · rw [hUr, hq]
    exact hder

/-- **Our pairs are pairs of upstream's space `𝔘^c_j`** (Core, `def:pair-space`), the converse of `exists_mem_pairSpace_of_upstream`, in the range of the
constants of `def:derived-minimiser` (`PairGridGood`) and for small radii. -/
theorem exists_pairOnEquiv_mem_pairSpace [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    {h : ℕ} (hLh : R₀.L = 2 * h + 1) (hh : 1 ≤ h) (hpg : PairGridGood G hG hGc hconn h hh P₀) :
    ∃ cα : ℝ, 0 < cα ∧ ∀ {C' : CubeSystem} (P : PairSpaceParams N C' G) {he : C'.eM ≤ C'.mT} {R : ℕ} [NeZero R]
      (D : DomainSeq C'.toScales C'.eM he R), C'.L = R₀.L → P.setting.pair.P.SameNumbers P₀ →
      2 * (27 + C'.L) * C'.L ^ P.setting.pair.mc ≤ C'.L ^ C'.eM →
      ∀ {j : ℕ} {X : Finset (Site C'.size)} {α₀ α₁ γ₀ : ℝ}, 0 ≤ α₀ → 0 < α₁ → 0 ≤ γ₀ → (C'.L : ℝ) ^ 2 * α₀ ≤ cα → (C'.L : ℝ) * α₁ ≤ cα →
      ∀ q ∈ pairSpace P j X α₀ α₁ γ₀, pairOnEquiv (D.ef_preimage_toTorus X) q ∈
        RetainedSmallField.pairSpace (P.setting.pair.transport D.toSeqDom rfl rfl P.setting.pair.mc_le) j (C'.toTorus X) α₀ α₁ γ₀ := by
  obtain ⟨-, -, -, hB⟩ := (DomainSeq.exists_derivedBounds_of G hG hGc hconn h hh).choose_spec.choose_spec.choose_spec
  obtain ⟨cα, hcα, hdev⟩ := RetainedUnit.rep_dev_lieC G hG hGc R₀ P₀ hP₀
  refine ⟨cα, hcα, ?_⟩
  intro C' P he R _ D hL hsame hM j X α₀ α₁ γ₀ hα₀ hα₁ hγ₀ hs₀ hs₁ q hq
  obtain ⟨U, A', hrep, -, hder⟩ := hq
  set T := DomainSeq.torus C'.toScales C'.eM C'.eM_le_mT 1 0 (Nat.zero_le _)
  have hgood : P.setting.pair.P.Good := DerivedConstants.good_of_sameNumbers hL hsame hP₀
  have hme : P.setting.pair.mc + 1 ≤ C'.eM := (Nat.le_succ _).trans P.setting.pair.mc_add_two_le
  have hXT := T.ef_preimage_toTorus X
  have hrepT := hrep.pairSpaceRep P T hα₁.le hγ₀ hder
  have eU := SupportField.supportedConfigValue_toSupportedOfEq hXT U
  have eq' : pairConfig T.toSeqDom (pairOnEquiv hXT q) = q.toConfig.cast T.size_eq_N0 :=
    (pairConfig_eq_cast hXT _).trans (by rw [Equiv.symm_apply_apply])
  refine ⟨_, _, hrep.pairSpaceRep P D hα₁.le hγ₀ ?_⟩
  refine hB T D (hL.trans hLh) P.setting.pair.P hgood (hpg.bounds.same hsame hL) P.setting.pair.mc_le P.setting.pair.m₁_le P.setting.pair.L_mul_R₂_mul_le
    P.setting.ten_mul_lt hme j (C'.toTorus X) α₀ (U.extend 1).toConfig q.toConfig ?_ hder
  intro m hmk Z hm1 hmj hZX hZ b
  have h1 := hdev T.toSeqDom (P.setting.pair.transport T.toSeqDom rfl rfl P.setting.pair.mc_le) hL hsame P.setting.layer_ϱb.ge hM hα₀ hα₁ hs₀ hs₁ hrepT
    m hmk Z hm1 hmj hZX hZ b
  rw [eU, eq'] at h1
  exact h1

end WilsonLoop

end CoreLean
