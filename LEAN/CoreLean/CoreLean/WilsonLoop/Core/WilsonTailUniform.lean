module

public import CoreLean.WilsonLoop.Core.EnlargeCount
public import CoreLean.WilsonLoop.Core.BoxShellCount
public import CoreLean.WilsonLoop.Core.FinerGeometry
public import CoreLean.WilsonLoop.Core.WilsonTailReal

/-!
# The Wilson tail uniformly in the order — `lem:wilson-tail`

The Wilson part of a component differs from its local part `Label.localWilsonPartInner` by the tail
of `lem:wilson-tail` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`).  All its terms can be
counted with the layers of the label localised to the body of the component.
Near the complement of `X` these are `n`, and the number `𝒩_𝖻` of the sites of `X^∼` outside `W_h`
in the units of these layers is at most `3 N (100 L M R_{h+1})⁴`.  So the tail is bounded uniformly
in the order `n`, in the following sense: apart from the constants, the bounds `a_⋆ + b`, `t`,
`β_max` and the factor `e^{-δ₂MR_n/8}`, it contains the numbers `N`, `g_n⁻²` and `(L M R_{h+1})⁴`
only.  For admissible parameters `N` and `(L M R_{h+1})⁴` are at most powers of `ℓ_n = log ĝ_n⁻²`,
as in the Core.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.wilsonCount_bodyDomain_le`: the bound of `𝒩_𝖻`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.norm_wilsonBrackets_le`: the five brackets together.
* `CoreLean.WilsonLoop.MinimiserConstants.exists_norm_wilsonPart_sub_localInner_le`: the tail.

## Implementation notes

With the layers of the sequence localised to `X` the number `𝒩_𝖻` is not bounded in `n`
(`Label.IsSmallOld.pow_three_le_wilsonCount`).  So the bracket (5), the only term with plaquettes
next to the complement of `X`, is counted separately
(`MinimiserConstants.exists_norm_wilsonCollar_sub_le_pow`).

## References

Core, `lem:wilson-tail`, `def:wilson-part`, `lem:treated-coupling`(iii),
`prop:wilson-local-complex`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SupportField _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

namespace Label

/-! ### The count in the layers of the body -/

section Count

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The number of the sites of `X^{∼k}`** (Core, `def:treated-components`(i)): at most
`(100 (2k + 1) M R_n a_n)⁴` in units of `a₀`. -/
theorem IsSmallOld.card_componentNbhd_le (hX : ℓ.IsSmallOld P X) (k : ℕ) :
    #(ℓ.componentNbhd X k) ≤ (100 * (2 * k + 1) * (C.M * C.R n * C.L ^ n)) ^ 4 := by
  have hW := hX.inCube.card_le
  rw [componentNbhd, ← hX.isUnion_r.unionSites_inner, CubeGrid.enlargeSites_unionSites,
    CubeGrid.card_unionSites]
  rw [← hX.isUnion_r.unionSites_inner, CubeGrid.card_unionSites] at hW
  calc _ ≤ (2 * k + 1) ^ 4 * #((C.r n ℓ.ord_le).inner ((C.pi n ℓ.ord_le).unionSites X)) *
        (C.r n ℓ.ord_le).side ^ 4 :=
        Nat.mul_le_mul_right _ (Cubes.card_enlargeIter_le_two_mul_add_one k _)
    _ ≤ (2 * k + 1) ^ 4 * (100 * (C.M * C.R n * C.L ^ n)) ^ 4 := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ hW
    _ = _ := by ring

/-- The number of the sites of `X^∼` is at most `(300 M R_n a_n)⁴` in units of `a₀`. -/
theorem IsSmallOld.card_componentNbhd_one_le (hX : ℓ.IsSmallOld P X) :
    #(ℓ.componentNbhd X 1) ≤ (300 * (C.M * C.R n * C.L ^ n)) ^ 4 :=
  hX.card_componentNbhd_le 1

/-- **The number `𝒩_𝖻` in the layers of the body** (Core, `lem:wilson-tail`): the sum of
`(a₀/a_{j(x)})⁴` over the sites `x` of `X^∼` outside `W_h`, `j(x)` the layer of the sequence of the
label localised to the body of `X`, is at most `3 N (100 L M R_{h+1})⁴`.  The Core has
`(N + 1)(103 L² M R_n)⁴`; for admissible parameters and small couplings `R_{h+1} ≤ L R_n`
(`AdmissibleConstants.eventually_R_oldOrder_succ_le_mul`), as at most one of the steps from `h + 1`
to `n` is rare (`lem:component-sizes`(i)), and the two numbers are the same up to a factor which
depends on `L` only. -/
theorem IsSmallOld.wilsonCount_bodyDomain_le (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔟 : BoundaryParams C G) :
    ℓ.wilsonCount P X (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).toDomSeq.sc ≤
      3 * P.depth * (100 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 := by
  classical
  set B := ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0) with hB
  have hsn (x : Site C.size) : B.toDomSeq.sc x ≤ n :=
    DomainSeq.le_of_mem_Ω (DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n))
      ((B.toDomSeq.mem_iff x _).2 le_rfl)
  -- in `X^∼` the layers are those of the label
  have hs {x : Site C.size} (hx : x ∈ ℓ.componentNbhd X 1) {i : ℕ} (hi : i ≤ n)
      (h : x ∈ ℓ.Ω i) : i ≤ B.toDomSeq.sc x := by
    refine (B.toDomSeq.mem_iff x i).1 ?_
    rw [DomainSeq.toDomSeq_Ω, hB, labelSeqOn, DomainSeq.localisedSeq_Ω_of_le hi]
    refine mem_inter.2 ⟨h, C.mem_minimalDomain_of_le_two_mul_dinf hL 𝔟.M₁_le 𝔟.eMc_add_two_le
      ℓ.ord_le (fun y hy ↦ ?_) hi⟩
    have hd := (C.r n ℓ.ord_le).distGE_enlargeSites_compl 1 (ℓ.componentNbhd X 1)
    rw [one_mul, CubeSystem.r_side, componentNbhd, CubeGrid.enlargeSites_enlargeSites] at hd
    have := hd x hx y (mem_compl.2 fun h ↦ mem_compl.1 hy (componentNbhd_two_subset_bodyDomain h))
    omega
  have hLR : (3 : ℝ) * (C.M * C.R n) ≤ C.L * C.M * C.R (P.oldOrder n + 1) := by
    have h₁ : (C.R n : ℝ) ≤ C.R (P.oldOrder n + 1) := by
      exact_mod_cast C.R_le_R hX.oldOrder_lt ℓ.ord_le
    have h₂ : (3 : ℝ) ≤ C.L := by exact_mod_cast C.three_le_L
    rw [mul_assoc (C.L : ℝ)]
    gcongr
  rw [wilsonCount, ← sum_filter_add_sum_filter_not _ (· ∈ (C.pi n ℓ.ord_le).unionSites X)]
  refine (add_le_add (hX.sum_spacing_pow_le (fun x hx ↦ ?_) (fun x _ ↦ hsn x) fun x hx i hi h ↦
    hs (mem_sdiff.1 (mem_filter.1 hx).1).1 hi h) (b := _)
      (d := P.depth * (100 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4) ?_).trans_eq (by ring)
  · obtain ⟨hx, hxX⟩ := mem_filter.1 hx
    exact mem_sdiff.2 ⟨hxX, (mem_sdiff.1 hx).2⟩
  -- the sites outside `X`
  have hN : (1 : ℝ) ≤ P.depth := by exact_mod_cast P.one_le_depth
  have hsp : (C.spacing 0 / C.spacing n : ℝ) = ((C.L : ℝ) ^ n)⁻¹ := by
    rw [Scales.spacing_div_spacing]
    simp
  have hL₀ : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  calc _ ≤ ∑ _x ∈ ℓ.componentNbhd X 1, ((C.L : ℝ) ^ n)⁻¹ ^ 4 := by
        refine (sum_congr rfl fun x hx ↦ ?_).trans_le (sum_le_sum_of_subset_of_nonneg
          ((filter_subset _ _).trans sdiff_subset) fun _ _ _ ↦ by positivity)
        obtain ⟨hx, hxX⟩ := mem_filter.1 hx
        have hx := (mem_sdiff.1 hx).1
        rw [(hsn x).antisymm (hs hx le_rfl (hX.mem_Ω_of_mem_componentNbhd_of_notMem hx hxX)), hsp]
    _ ≤ (300 * (C.M * C.R n * C.L ^ n)) ^ 4 * ((C.L : ℝ) ^ n)⁻¹ ^ 4 := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast hX.card_componentNbhd_one_le
    _ = (100 * (3 * (C.M * C.R n))) ^ 4 := by
        field_simp
        ring
    _ ≤ 1 * (100 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 := by
        rw [one_mul]
        gcongr
    _ ≤ _ := by gcongr

end Count

/-! ### The terms of the tail at the real minimisers -/

namespace AreSmallOld.IsWilsonTailAt

variable [CompactSpace G.carrier] {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L}
  {𝔟 : BoundaryParams C G} {X : Finset (C.pi n ℓ.ord_le).Idx} {a b t : ℝ}
  {F c₁ c₃ c₀ U₀ Uₙ : GField G C.size} {V₁ V₀ : Data G C.toScales} {V : GField G (C.cellNum n)}
  {body full box free : Config N C.size}

/-- **Replacing the four values by their real representatives** (Core, `lem:wilson-tail`).
Only the bonds in the specified supports enter the actions. -/
theorem brackets_sub_outerCoupling_eq [NeZero N]
    (h : h𝒳.IsWilsonTailAt hL 𝔟 X a b t F c₁ c₃ c₀ U₀ Uₙ V₁ V₀ V body full box free)
    (g : ℕ → ℝ) (φ : ℕ → Site C.size → ℝ) :
    ℓ.wilsonBrackets X g φ body full c₀.toConfig box free - ℓ.wilsonOuterCoupling X g φ body =
    ℓ.wilsonBrackets X g φ c₁.toConfig c₃.toConfig c₀.toConfig U₀.toConfig Uₙ.toConfig -
      ℓ.wilsonOuterCoupling X g φ c₁.toConfig := by
  have he : plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) 1 box =
      plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) 1 U₀.toConfig :=
    plaquetteActionOn_eq_of_eqOnBondsIn_gauge (u := 1) (by rw [Config.gauge_one]; exact h.box_eq)
  rw [← wilsonActions_sub_localInner_eq, ← wilsonActions_sub_localInner_eq,
    weightedAction_congr_of_bondsIn h.body_eq (fun _ hx _ _ hμν ↦
      plaqCorners_subset_bodyDomain (Set.mem_of_indicator_ne_zero hx) hμν.ne),
    weightedAction_congr_of_bondsIn h.full_eq (fun _ hx _ _ hμν ↦
      plaqCorners_subset_bodyDomain (Set.mem_of_indicator_ne_zero hx) hμν.ne),
    plaquetteAction_congr_of_eqOnBondsIn (ζ := ℓ.boxActionWeight X)
      (fun _ ↦ boxActionWeight_eq_zero_of_not_subset) h.box_eq,
    plaquetteAction_congr_of_eqOnBondsIn (ζ := ℓ.boxActionWeight X)
      (fun _ ↦ boxActionWeight_eq_zero_of_not_subset) h.free_eq,
    localWilsonPartInner, he, localWilsonPartInner]

/-- **The coupling term of the outer plaquettes, in the layers of the body** (Core,
`lem:wilson-tail`): at most `3 (N+1) β_max 𝒩_𝖻 t²`. -/
theorem norm_outerCoupling_le [NeZero N]
    (h : h𝒳.IsWilsonTailAt hL 𝔟 X a b t F c₁ c₃ c₀ U₀ Uₙ V₁ V₀ V body full box free)
    (hsep : ℓ.Separated) {φ : ℕ → Site C.size → ℝ} (hφ : ℓ.AreCutoffs φ) {g : ℕ → ℝ} {β : ℝ}
    (hβ : ∀ i, P.oldOrder n ≤ i → i ≤ n → |(g (i - 1) ^ 2)⁻¹ - (g i ^ 2)⁻¹| ≤ β) :
    ‖ℓ.wilsonOuterCoupling X g φ c₁.toConfig‖ ≤ 3 * (P.depth + 1) * β *
      ℓ.wilsonCount P X (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).toDomSeq.sc * t ^ 2 := by
  refine (h𝒳 X h.mem).norm_wilsonOuterCoupling_le hsep hφ hβ _ c₁ fun p hp hx _ ↦ ?_
  obtain ⟨hx, hx'⟩ := mem_sdiff.1 hx
  have hn := (h𝒳 X h.mem).oldOrder_lt
  -- the base point lies in `Ω₁`, so that the plaquette lies in `W⁺`
  have hΩ : p.1 ∈ ℓ.Ω 1 := by
    by_cases hxX : p.1 ∈ (C.pi n ℓ.ord_le).unionSites X
    · exact by_contra fun h' ↦ hx' ((h𝒳 X h.mem).sdiff_Ω_one_subset_oldNbhd 0
        (mem_sdiff.2 ⟨hxX, h'⟩))
    · exact ℓ.toDomainSeq.Ω_anti (Nat.one_le_of_lt hn)
        ((h𝒳 X h.mem).mem_Ω_of_mem_componentNbhd_of_notMem hx hxX)
  have hY : p ∈ plaquettesIn (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) := mem_plaquettesIn.2 ⟨hp,
    subset_inter (plaqCorners_subset_bodyDomain hx hp.ne) fun z hz ↦ by_contra fun hzW ↦
      ℓ.hasCollar_supportPlus.notMem_Ω_one_of_mem_plaqCorners hp.ne hz hzW
        (mem_plaqCorners_self _ _ _) hΩ⟩
  apply h.body_plaq p <;> assumption

end AreSmallOld.IsWilsonTailAt

end Label

/-! ### The tail -/

namespace Label

/-- The five differences with their signs, each at most a multiple of one number. -/
private theorem norm_five_le_mul {u v w z q : ℂ} {A₁ A₂ A₃ A₄ A₅ s : ℝ} (hu : ‖u‖ ≤ A₁ * s)
    (hv : ‖v‖ ≤ A₂ * s) (hw : ‖w‖ ≤ A₃ * s) (hz : ‖z‖ ≤ A₄ * s) (hq : ‖q‖ ≤ A₅ * s) :
    ‖-u + v - w + z + q‖ ≤ (A₁ + A₂ + A₃ + A₄ + A₅) * s := by
  have h₁ := norm_add_le (-u + v - w + z) q
  have h₂ := norm_add_le (-u + v - w) z
  have h₃ := norm_sub_le (-u + v) w
  have h₄ := norm_add_le (-u) v
  rw [norm_neg] at h₄
  linarith

/-- **The five brackets together** (Core, the end of the proof of `lem:wilson-tail`): if each of the
five brackets has its bound, with the common factors `e` and `f`, then their sum with the signs is
at most `A(g_n⁻²𝒩_𝖻 + N g_n⁻²T⁴)ef`, `T = L M R_{h+1}`.  The bracket (1) has this form, the
brackets (2)–(4) have the first term only, and (5) has `g_n⁻²(L M R_n)⁴` with `R_n ≤ R_{h+1}`. -/
theorem IsSmallOld.norm_wilsonBrackets_le [NeZero N] {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) {g : ℕ → ℝ}
    {φ : ℕ → Site C.size → ℝ} {c₁ c₃ c₀ U₀ V : Config N C.size} (j : Site C.size → ℕ)
    {A₁ A₂ A₃ A₄ A₅ e f : ℝ} (h₂ : 0 ≤ A₂) (h₃ : 0 ≤ A₃) (h₄ : 0 ≤ A₄) (h₅ : 0 ≤ A₅) (he : 0 ≤ e)
    (hf : 0 ≤ f)
    (H₁ : ‖plaquetteAction ((fun p ↦ invCouplingSq g φ n p.1) * ℓ.wilsonInnerWeight X) c₁ -
        plaquetteAction ((fun p ↦ invCouplingSq g φ n p.1) * ℓ.wilsonInnerWeight X) c₀‖ ≤
      A₁ * ((g n ^ 2)⁻¹ * ℓ.wilsonCount P X j +
        P.depth * (g n ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) * e * f)
    (H₂ : ‖((g n ^ 2)⁻¹ : ℝ) * (plaquetteAction (ℓ.wilsonInnerWeight X) c₃ -
        plaquetteAction (ℓ.wilsonInnerWeight X) V)‖ ≤
      A₂ * (g n ^ 2)⁻¹ * ℓ.wilsonCount P X j * e * f)
    (H₃ : ‖((g n ^ 2)⁻¹ : ℝ) *
        (plaquetteAction (ℓ.wilsonInnerWeight X - ℓ.boxActionWeight X) U₀ -
          plaquetteAction (ℓ.wilsonInnerWeight X - ℓ.boxActionWeight X) V)‖ ≤
      A₃ * (g n ^ 2)⁻¹ * ℓ.wilsonCount P X j * e * f)
    (H₄ : ‖((g n ^ 2)⁻¹ : ℝ) * (plaquetteAction (ℓ.wilsonOuterWeight X) c₃ -
        plaquetteAction (ℓ.wilsonOuterWeight X) c₁)‖ ≤
      A₄ * (g n ^ 2)⁻¹ * ℓ.wilsonCount P X j * e * f)
    (H₅ : ‖((g n ^ 2)⁻¹ : ℝ) * (plaquetteAction (ℓ.wilsonCollarWeight X) c₀ -
        plaquetteAction (ℓ.wilsonCollarWeight X) U₀)‖ ≤
      A₅ * (g n ^ 2)⁻¹ * (C.L * C.M * C.R n : ℝ) ^ 4 * e * f) :
    ‖ℓ.wilsonBrackets X g φ c₁ c₃ c₀ U₀ V‖ ≤
      (A₁ + A₂ + A₃ + A₄ + A₅) * ((g n ^ 2)⁻¹ * ℓ.wilsonCount P X j +
        P.depth * (g n ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) * e * f := by
  set y : ℝ := P.depth * (g n ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 with hy
  have hy₀ : 0 ≤ y := by positivity
  have hg : 0 ≤ (g n ^ 2)⁻¹ := by positivity
  have hc₀ : 0 ≤ ℓ.wilsonCount P X j := by unfold wilsonCount; positivity
  have lift {A t : ℝ} (hA : 0 ≤ A) (ht : t ≤ (g n ^ 2)⁻¹ * ℓ.wilsonCount P X j + y) :
      A * t * e * f ≤ A * (((g n ^ 2)⁻¹ * ℓ.wilsonCount P X j + y) * e * f) := by
    rw [mul_assoc A, mul_assoc A]
    gcongr
  have hc := le_add_of_nonneg_right hy₀ (a := (g n ^ 2)⁻¹ * ℓ.wilsonCount P X j)
  have h₅' : (g n ^ 2)⁻¹ * (C.L * C.M * C.R n : ℝ) ^ 4 ≤
      (g n ^ 2)⁻¹ * ℓ.wilsonCount P X j + y := by
    refine le_add_of_nonneg_of_le (mul_nonneg hg hc₀) ?_
    have hR : (C.R n : ℝ) ≤ C.R (P.oldOrder n + 1) := by
      exact_mod_cast C.R_le_R hX.oldOrder_lt ℓ.ord_le
    have hN : (1 : ℝ) ≤ P.depth := by exact_mod_cast P.one_le_depth
    rw [hy, mul_assoc (P.depth : ℝ)]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hN)
    gcongr
  rw [mul_assoc A₂] at H₂
  rw [mul_assoc A₃] at H₃
  rw [mul_assoc A₄] at H₄
  rw [mul_assoc A₅] at H₅
  rw [mul_assoc (A₁ + A₂ + A₃ + A₄ + A₅), mul_assoc (A₁ + A₂ + A₃ + A₄ + A₅)]
  exact norm_five_le_mul (H₁.trans_eq (by rw [mul_assoc A₁, mul_assoc A₁])) (H₂.trans (lift h₂ hc))
    (H₃.trans (lift h₃ hc)) (H₄.trans (lift h₄ hc)) (H₅.trans (lift h₅ h₅'))

end Label

namespace MinimiserConstants

open Label

variable [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}

/-- **The tail of the Wilson part at a real pair, uniformly in the order** (Core, `lem:wilson-tail`,
`def:wilson-part`).  The forms of the chain are given, and `IsWilsonTailAt` identifies the
configurations of the Wilson part with real minimisers on their supports (`prop:chain-real` at the
new background).  With `T = L M R_{h+1}` and the number `𝒩_𝖻` of the sites of `X^∼` outside `W_h` in
the units of the layers of the label localised to the body of `X`,

`|𝖶_X - W^loc_X| ≤
  A(g_n⁻²𝒩_𝖻 + N g_n⁻²T⁴)(a_⋆ + b)² e^{-δ₂MR_n/8} + 3(N + 1)β_max 𝒩_𝖻 t²`.

This is the bound of the Core with `3` for `6`.  Here `𝒩_𝖻 ≤ 3N(100T)⁴`
(`Label.IsSmallOld.wilsonCount_bodyDomain_le`).  The two thresholds `C_s`, `c_s` depend on the
constants of the minimisers only, and `A` also on those of their comparison.  The condition on the
depth is the third bound of `eq:cascade-factor-bounds` at the order `n`
(`AdmissibleConstants.CascadeFactorBounds.sqrt_depth_le`). -/
theorem exists_norm_wilsonPart_sub_localInner_le (hr : G.IsLogRadius r) (hG : G.LieInput)
    (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {C : CubeSystem} (𝔫 : StageNumbers C G) {eMc : ℕ} {Kd : BackgroundFieldNumbers},
      𝔫.MinimiserSetting K hr hG eMc → K.TwoMinimisersComparison hr hG eMc Kd Q →
    ∀ {P : ROperationParams} {b : ℝ}
      (hnum : K.IsWilsonTailNumbers Q Kd C eMc 𝔫.cubeTest.M₁ Cs cs P.aStar b),
      32 * Real.log C.L ≤ 27 * Q.δ₂ * (C.L : ℝ) ^ eMc →
    ∀ {n : ℕ} {ℓ : Label C n} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
      {s : StepNumbers} {T : ThresholdData} {β : ℝ} {φ : ℕ → Site C.size → ℝ},
      ℓ.Separated → ℓ.AreCutoffs φ → s.IsAdmissible T C → 𝔫.g = s.g →
      (∀ i, P.oldOrder n ≤ i → i ≤ n → |(s.g (i - 1) ^ 2)⁻¹ - (s.g i ^ 2)⁻¹| ≤ β) →
      (1 + T.β₀) * Real.sqrt P.depth ≤ Real.log (s.ĝ n ^ (-2 : ℤ)) →
      T.γ ≤ Real.exp (-(9 * β)) →
    ∀ {X : Finset (C.pi n ℓ.ord_le).Idx} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {s₀ t : ℝ} {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
      {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
      {H₁ H₂ H₃ : Form1 N C.size} {F c₁ c₃ c₀ U₀ Uₙ : GField G C.size}
      {V₁ V₀ : Data G C.toScales} {V : GField G (C.cellNum n)},
      h𝒳.IsWilsonTailAt hnum.le_L 𝔫.toBoundaryParams X P.aStar b t F c₁ c₃ c₀ U₀ Uₙ V₁ V₀ V
        (h𝒳.bodyConfig hnum.le_L 𝔫 R s₀ X 𝒵 F.toConfig f H₁ H₂ H₃)
        (h𝒳.fullConfig hnum.le_L 𝔫 X 𝒵 F.toConfig)
        (𝒵.boxConfig 𝔫 R s₀ X F.toConfig) (𝒵.freeConfig 𝔫 X F.toConfig) →
      ‖h𝒳.wilsonPart hnum.le_L 𝔫 R s₀ X φ 𝒵 F.toConfig f H₁ H₂ H₃ -
        ℓ.localWilsonPartInner X 𝔫.g φ c₀.toConfig (𝒵.boxConfig 𝔫 R s₀ X F.toConfig)‖ ≤
      A * ((𝔫.g n ^ 2)⁻¹ * ℓ.wilsonCount P.toOperationParams X
          (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc +
        P.depth * (𝔫.g n ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) *
        (P.aStar + b) ^ 2 * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) +
      3 * (P.depth + 1) * β * ℓ.wilsonCount P.toOperationParams X
        (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc * t ^ 2 := by
  obtain ⟨B₁, hb₁, d₁, hd₁, H₁⟩ := exists_norm_wilsonInner_sub_le hr hG K
  obtain ⟨B₂, -, d₂, hd₂, H₂⟩ := exists_norm_wilsonFree_sub_le hr hG K
  obtain ⟨B₃, -, d₃, hd₃, H₃⟩ := exists_norm_wilsonBox_sub_le hr hG K
  obtain ⟨B₄, -, d₄, hd₄, H₄⟩ := exists_norm_wilsonOuter_sub_le hr hG K
  obtain ⟨B₅, -, d₅, hd₅, H₅⟩ := exists_norm_wilsonCollar_sub_le_pow hr hG K
  refine ⟨max B₁ (max B₂ (max B₃ (max B₄ B₅))), hb₁.trans (le_max_left ..),
    min d₁ (min d₂ (min d₃ (min d₄ d₅))), by positivity, fun Q ↦ ?_⟩
  obtain ⟨A₁, ha₁, H₁⟩ := H₁ Q
  obtain ⟨A₂, ha₂, H₂⟩ := H₂ Q
  obtain ⟨A₃, ha₃, H₃⟩ := H₃ Q
  obtain ⟨A₄, ha₄, H₄⟩ := H₄ Q
  obtain ⟨A₅, ha₅, H₅⟩ := H₅ Q
  refine ⟨A₁ + A₂ + A₃ + A₄ + A₅, by positivity, ?_⟩
  intro C 𝔫 eMc Kd hS hcomp P b hnum hδ n ℓ 𝒳 h𝒳 s T β φ hsep hφ hs hg hβ hdepth hγ
    X R s₀ t 𝒵 f J₁ J₂ J₃ F c₁ c₃ c₀ U₀ Uₙ V₁ V₀ V h
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  obtain rfl := hS.eMc_eq
  have hK := hS.isMinimalOrbit
  let 𝔟 := 𝔫.toBoundaryParams
  let j := (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).toDomSeq.sc
  have hj (x : Site C.size) := ((ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).toDomSeq.mem_iff x _).2 le_rfl
  have hjn (x : Site C.size) : j x ≤ n :=
    DomainSeq.le_of_mem_Ω (DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)) (hj x)
  have hjℓ (x : Site C.size) : j x ≤ ℓ.toDomainSeq.toDomSeq.sc x :=
    ℓ.le_sc_iff.2 (DomainSeq.localisedSeq_Ω_subset _ (hj x))
  have hX := h𝒳 X h.mem
  have m₁ := h.body_min
  have m₃ := h.full_min
  have m₀ := h.label_min
  have mB := h.box_min
  have mF := h.free_min
  have ha₀ : 𝔫.toBoundaryParams.a₀v = K.a₀v := hS.a₀v_eq
  rw [ha₀] at m₁ m₃ m₀ mB mF
  obtain ⟨_, ax₁⟩ := h.body_ax
  obtain ⟨_, ax₃⟩ := h.full_ax
  obtain ⟨_, ax₀⟩ := h.label_ax
  obtain ⟨_, axB⟩ := h.box_ax
  obtain ⟨_, axF⟩ := h.free_ax
  rw [AreSmallOld.wilsonPart_sub_localInner_eq, h.brackets_sub_outerCoupling_eq, hg]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (h.norm_outerCoupling_le hsep hφ hβ))
  refine hX.norm_wilsonBrackets_le j ha₂ ha₃ ha₄ ha₅ (by positivity) (by positivity)
    ?_ ?_ ?_ ?_ ?_
  · exact H₁ 𝔟 hK hcomp (hnum.mono (by simp) (by simp))
      hδ h𝒳 h.mem hsep hφ hs hβ hdepth hγ (V := V₁) (V' := V₀)
      (h.innerBonds hX hnum.le_L b).1 (h.innerBonds hX hnum.le_L b).2 h.innerData
      m₁ m₀ ax₁ ax₀ h.layerZero_eq j fun x _ ↦ hjℓ x
  · exact H₂ 𝔟 hK hcomp (hnum.mono (by simp [le_max_iff]) (by simp [min_le_iff]))
      h𝒳 h.mem (fun _ _ _ ↦ by rw [cubeData_self])
      (fun _ _ _ _ _ ↦ (bondDeviation_self _ _).trans_le zero_le) h.freeData
      m₃ mF ax₃ axF j hjn (s.g n)
  · have hm : 𝔫.cubeTest.M₁ = K.M₁ := hS.M₁_eq
    specialize H₃ hK hcomp (C := C) (he := 𝔫.cubeTest.heMc) (aStar := P.aStar) (b := b)
    rw [← hm] at H₃
    exact H₃ (hnum.mono (by simp [le_max_iff]) (by simp [min_le_iff])) hX
      (h.boxBonds hX minimalSeq_Ω_succ) h.boxData mB mF axB axF j hjn (s.g n)
  · exact H₄ 𝔟 hK hcomp (hnum.mono (by simp [le_max_iff]) (by simp [min_le_iff]))
      h𝒳 h.mem (V := V₁) (fun c hc ↦
        have hc := hX.mem_layerBonds_of_mem_outerRegion 𝔟 hc
        h.body_top hnum.le_L c hc.1 hc.2.1 hc.2.2) h.outerData
      m₃ m₁ ax₃ ax₁ j hjn (s.g n)
  · exact H₅ 𝔟 hK hcomp (hnum.mono (by simp [le_max_iff]) (by simp [min_le_iff])) hδ
      hX (h.collarBonds hX) h.collarData m₀ mB ax₀ axB (s.g n)

end MinimiserConstants

end CoreLean.WilsonLoop
