module

public import CoreLean.WilsonLoop.Core.ComponentMassLocal
public import CoreLean.WilsonLoop.Core.LocalReference
public import CoreLean.WilsonLoop.Core.StepWeightRegular
public import CoreLean.WilsonLoop.Core.WilsonTailAtData

/-!
# The third configuration of the body is regular near the components of the steps

Core (`BALABAN_CORE.tex`), the proof of `prop:lumped-real`, "The parts of `𝖥_X`", for the kernels (K5): "Even after enlargement by `R₁M₁` only layers `j` and `j + 1` occur by `eq:old-component`, so `c₁` satisfies `eq:plaquette-regular` there with `2B₃a_⋆`".
Let `X` be a small and old component of a label of the order `n`, and let `𝒳` be the component `Z_{j+1} ∩ X` of the step to the order `j + 1 ≤ n`. The neighbourhood `𝒳_Ω^{[m]}`, on which the kernel of the step is formed, lies in `X^{∼1}`. There the domains
of the label localised to the body are those of the step, and `c₁` is a minimal configuration for data which are regular with the constant `2a_⋆`.

* `Label.restrict_mem_regularFields_of_body`: a field which is regular on the body is regular for an earlier label on a set in `X^{∼1}`.
* `Label.IsSmallOld.compZone_subset`: the position of the neighbourhood `𝒳_Ω^{[m]}`.
* `Label.AreSmallOld.IsWilsonTailAt.restrict_mem_regularFields_compZone`: `c₁` is regular there with the constant `2B₃a_⋆`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid SupportField CoreTerm

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N}

namespace Label

/-- **A field which is regular on the body of `X` is regular for an earlier label near `X`** (Core, the proof of `prop:lumped-real`): on a set in `X^{∼1} ∩ W⁺`, where the domains of the two labels agree, the domains of the label localised to the body are those of the label. -/
theorem restrict_mem_regularFields_of_body {n : ℕ} {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx} (hL : 28 ≤ C.L) (hn : 1 ≤ n) (𝔟 : BoundaryParams C G) {m : ℕ} {ℓ' : Label C m} {S A : Finset (Site C.size)} (hA : ℓ.ExtendsIn ℓ' S)
    (hAS : A ⊆ S) (hAX : A ⊆ ℓ.componentNbhd X 1) (hAW : A ⊆ ℓ.supportPlus) {F : GField G C.size} {α : ℝ}
    (hF : restrict (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) F ∈ regularFields (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)) (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) 𝔟.hG α) :
    restrict A F ∈ regularFields ℓ'.toDomainSeq A 𝔟.hG α := by
  have hmin := componentNbhd_one_subset_minimalDomain (ℓ := ℓ) (X := X) (k := 0) hL 𝔟.M₁_le 𝔟.eMc_add_two_le
  refine restrict_mem_regularFields_of_inter_subset (subset_inter ((hAX.trans hmin).trans (minimalDomain_subset hn)) hAW) (fun i x hx ↦ ?_) hF
  obtain ⟨h1, h2⟩ := mem_inter.1 hx
  rcases le_or_gt i m with hi | hi
  · rw [labelSeqOn, DomainSeq.localisedSeq_Ω_of_le (hi.trans hA.ord_le)]
    exact mem_inter.2 ⟨(mem_inter.1 ((Finset.ext_iff.1 (hA.sets i hi).1 x).2 (mem_inter.2 ⟨h1, hAS h2⟩))).1, minimalDomain_anti (hi.trans hA.ord_le) (hmin (hAX h2))⟩
  · exact absurd h1 (by rw [show ℓ'.toDomainSeq.Ω i = ∅ from ℓ'.Ω_of_lt i hi]; exact notMem_empty x)

variable [CompactSpace G.carrier] [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}

/-- The neighbourhood `𝒳_Ω^{[m]}` of a component `𝒳` lies within a cube of `𝗋_{n+1}` of `𝒳`. -/
theorem exists_dinf_le_of_mem_compZone {m : ℕ} (hm : m + 1 ≤ C.R (n + 1)) {Y : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx} (hY : Y ∈ (stepLabel T Ω R Λ).largeComponents) {z : Site C.size} (hz : z ∈ compZone T Ω R Λ m Y) :
    ∃ w ∈ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites Y, dinf z w ≤ C.M * C.R (n + 1) * C.L ^ (n + 1) := by
  classical
  obtain ⟨c', hc', hcz⟩ := Cubes.mem_enlargeIter.1 (mem_unionSites.1 hz)
  obtain ⟨-, w, -, hwY, rfl⟩ := Finset.mem_filter.1 hc'
  have h1 := dinf_lt_of_near hcz
  rw [C.pi_side] at h1
  have h2 : (m + 1) * (C.M * C.L ^ (n + 1)) ≤ C.M * C.R (n + 1) * C.L ^ (n + 1) := (Nat.mul_le_mul_right _ hm).trans_eq (by ring)
  exact ⟨w, by rw [← unionSites_compCubes hY]; exact mem_unionSites.2 hwY, by rw [dinf_comm]; exact h1.le.trans h2⟩

/-- **The neighbourhood of the component of a step lies in `X^{∼1}`** (Core, `eq:old-component`), and in `X` for a step before the last one. -/
theorem IsSmallOld.compZone_subset {n' : ℕ} {ℓ : Label C n'} {P : OperationParams} {X : Finset (C.pi n' ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hh : P.oldOrder n' ≤ n) (hn : n < n') {m : ℕ} (hm : m + 1 ≤ C.R (n + 1))
    {Y : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx} (hY : Y ∈ (stepLabel T Ω R Λ).largeComponents) (hYX : (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites Y = ℓ.Z (n + 1) ∩ (C.pi n' ℓ.ord_le).unionSites X) :
    compZone T Ω R Λ m Y ⊆ ℓ.componentNbhd X 1 ∧ (n + 1 < n' → compZone T Ω R Λ m Y ⊆ (C.pi n' ℓ.ord_le).unionSites X) := by
  have h1 : n + 1 < n' → compZone T Ω R Λ m Y ⊆ (C.pi n' ℓ.ord_le).unionSites X := fun hlt z hz ↦ by
    obtain ⟨w, hw, hd⟩ := exists_dinf_le_of_mem_compZone hm hY hz
    rw [hYX] at hw
    exact hX.oldNbhd_subset_unionSites (hh.trans n.le_succ) hlt (by norm_num) (mem_oldNbhd_succ_of_dinf_le hlt (inter_Z_subset_oldNbhd hlt 0 hw)
      ((dinf_comm w z).le.trans (hd.trans (C.M_mul_R_mul_pow_le (n + 1).le_succ (hlt.trans_le ℓ.ord_le)))))
  refine ⟨fun z hz ↦ ?_, h1⟩
  rcases (Nat.succ_le_of_lt hn).lt_or_eq with hlt | rfl
  · exact unionSites_subset_componentNbhd _ _ (h1 hlt hz)
  · obtain ⟨w, hw, hd⟩ := exists_dinf_le_of_mem_compZone hm hY hz
    rw [hYX] at hw
    exact mem_componentNbhd_of_dinf_le ⟨w, (mem_inter.1 hw).2, hd.trans_eq (C.r_side _).symm⟩

/-- **The third configuration of the body is regular near the components of the steps** (Core, the proof of `prop:lumped-real`, the kernels (K5)): `c₁` is regular with the constant `2B₃a_⋆` on the neighbourhood `𝒳_Ω^{[m]}` of the component `𝒳 = Z_{n+1} ∩ X` of the step to the order
`n + 1`, for the domains of the step. -/
theorem AreSmallOld.IsWilsonTailAt.restrict_mem_regularFields_compZone {n' : ℕ} {ℓ : Label C n'} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n' ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G}
    {K' : MinimiserConstants G 𝔟.r C.L} (h𝔟 : 𝔟.IsOfMinimiser K') (hK' : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG) {X : Finset (C.pi n' ℓ.ord_le).Idx} {a b s : ℝ} {F c₁ c₃ c₀ U₀ Uₙ : GField G C.size} {V₁ V₀ : Data G C.toScales} {V : GField G (C.cellNum n')} {body full box free : Config N C.size}
    (h : h𝒳.IsWilsonTailAt hL 𝔟 X a b s F c₁ c₃ c₀ U₀ Uₙ V₁ V₀ V body full box free) (ha : 0 ≤ a) (haa : 2 * a ≤ 𝔟.a₁v) (hh : P.oldOrder n' ≤ n) (hn : n < n') {S : Finset (Site C.size)} (hA : ℓ.ExtendsIn (stepLabel T Ω R Λ) S) {m : ℕ}
    (hm : m + 1 ≤ C.R (n + 1)) {Y : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx} (hY : Y ∈ (stepLabel T Ω R Λ).largeComponents) (hYX : (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites Y = ℓ.Z (n + 1) ∩ (C.pi n' ℓ.ord_le).unionSites X)
    (hS : compZone T Ω R Λ m Y ⊆ S) :
    restrict (compZone T Ω R Λ m Y) c₁ ∈ regularFields (stepLabel T Ω R Λ).toDomainSeq (compZone T Ω R Λ m Y) 𝔟.hG (K'.B₃ * (2 * a)) := by
  have hX := h𝒳 X h.mem
  have h1 : 1 ≤ n := hX.isActive.one_le_oldOrder.trans hh
  have E := (h𝔟.minimiserHyp_labelSeqOn hK' (ℓ := ℓ) (𝔟.isUnion_grid_of_isUnion_pi (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 0)))).minimalOrbit.mem_regularFields_of_isMinimal (by positivity) haa h.innerData.regular_left h.body_min
  refine restrict_mem_regularFields_of_body hL (h1.trans hn.le) 𝔟 hA hS (hX.compZone_subset hh hn hm hY hYX).1 (fun z hz ↦ ?_) E
  have h2 : z ∈ ℓ.Ω n := (mem_inter.1 ((Finset.ext_iff.1 (hA.sets n n.le_succ).1 z).2 (mem_inter.2 ⟨compZone_subset hm Y hz, hS hz⟩))).1
  exact ℓ.mem_supportPlus_of_touch (h1.trans hn.le) (antitone_nat_of_succ_le ℓ.Ω_succ_subset h1 h2) (Cubes.near_refl 1 z)

end Label

end CoreLean.WilsonLoop
