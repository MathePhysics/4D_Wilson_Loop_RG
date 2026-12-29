module

public import CoreLean.WilsonLoop.Core.BodyFieldsDecay
public import CoreLean.WilsonLoop.Core.WilsonBodyOuterAtPair
public import CoreLean.WilsonLoop.Core.WilsonTailAtConstructionPairs

/-!
# The bound of `ω'_T` at the real pairs of the constructions — `prop:lumped-real`

The cubes `Δ` of (K4) of the body of a component `X` outside its inner part carry the terms
`-A(g''⁻²χ_Δ, c₁) + g_n⁻² A(χ_Δ, c₃^full)`, whose sum has the bound `ω'_T` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:lumped-real`).  This file proves the bound for the
fields `𝐇₁`, `𝐇₂`, `𝐇₃` of the chain at the real pairs of the constructions, with explicit numbers:

`A g_n⁻² 𝒩 (a_⋆² e^{-δ₂MR_n/8} + a_⋆ e^{-½δ₅MR_n}) + 3 β 𝒩 t²`, `t = 2L²B₃a_⋆`,

where `𝒩` is the number of the sites of the cubes in the units of the layer `n`, in which the cubes
lie.  At a pair with the hypotheses of the Wilson tail no size of a form is a hypothesis: the fields
are small on the outer bonds of the links by their decay
(`Label.AreSmallOld.AreRealBodyFields.areBodyFormsSmall`), and the smallness of the numbers follows
from that of `a_⋆` and `γ`.

**The order of the constants.**  First the size `c_d` of the polydiscs of the centres, from `G`,
`r_G` and `L`; then `C_s`, from the numbers `K` of `thm:minimiser`; then `A`, from the numbers `Q`
and `c_A` of the comparisons and from the numbers `W` of the walks; then the threshold `a₀` of
`a_⋆`; then the constants of the admissible system and `γ₀`.  The label, the pair and the fields
come last.  Neither `A` nor `γ₀` depends on the block size `M`.

## Main definitions

* `Label.AreSmallOld.HasWilsonBodyOuterBound`: the bound for all weights on the cubes outside
  `X^{∼1}`, at given fields.

## Main statements

* `AdmissibleConstants.eventually_mul_exp_neg_mul_R_le`: `B e^{-δMR_n} ≤ d` for `γ` small.
* `AdmissibleConstants.eventually_spacing_mul_norm_bodyThirdField_le`: `𝐇₁` is as small as wanted
  on the bonds of `𝖻_X ∖ X^{∼1}` for `γ` small.
* `MinimiserConstants.exists_hasWilsonBodyOuterBound_of_hasWilsonTailAt`: the bound at a real pair
  with the hypotheses of the Wilson tail.
* `MinimiserConstants.exists_hasWilsonBodyOuterBound_of_isWilsonTailBound`: the bound at the real
  pairs of `MinimiserConstants.IsWilsonTailBound`.

## Implementation notes

* **The rate.**  The Core has the rate `⅛δ₂` for the whole of `ω'_T`.  The change of the data of the
  links by the forms decays with the rate of the forms, which is `½δ₅` in `lem:kept-anchors`(i), so
  that the rate here is `min(⅛δ₂, ½δ₅)`.
* **The cubes.**  They are the cubes of `π_n` outside `X^{∼1}` with `Δ^{∼1} ⊆ 𝖻_X`.  The statement
  needs only that their union `Y` does not meet `X`.

## References

* Core, `prop:lumped-real`, `def:left-behind`(K4), `lem:component-hypotheses`, `lem:wilson-tail`,
  `lem:kept-anchors`(i), `def:chain-fields`, `def:admissible`.
-/

@[expose] public section

open Filter Finset

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Label

/-- **`B e^{-δMR_n}` is small for `γ` small** (Core, `def:admissible`(iii)), at every order of every
admissible system, for every block size: `R_n ≥ (log ĝ_n⁻²)^r` with `r ≥ 2`. -/
theorem AdmissibleConstants.eventually_mul_exp_neg_mul_R_le (a : AdmissibleConstants) {B δ d : ℝ}
    (hδ : 0 < δ) (hd : 0 < d) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → ĝ S.k ≤ γ →
      ∀ n ≤ S.k, B * Real.exp (-(δ * (S.M * S.R n))) ≤ d := by
  filter_upwards [a.eventually_forall_ref ((eventually_mul_exp_le_couplingThreshold B 0 one_pos hδ
    (one_lt_two.trans_le a.two_le_r)).and
      ((tendsto_couplingThreshold 1 0).eventually (ge_mem_nhds hd)))] with γ h S ĝ hS hg n hn
  obtain ⟨h₁, h₂⟩ := h hS hg n hn
  have hM : (1 : ℝ) ≤ S.M := by exact_mod_cast (pow_pos S.L_pos _ : 0 < S.M)
  exact (h₁ _ ((hS.log_rpow_le_R hn).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) hM))).trans h₂

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The form `𝐇₁` of the chain of the body is as small as wanted off `X^{∼1}`, for `γ` small**
(Core, `lem:component-hypotheses`(ii), `lem:kept-anchors`(i)), at every order of every admissible
system and for every block size: `a_n‖𝐇₁‖ ≤ c` on the bonds of `𝖻_X ∖ X^{∼1}`, by its decay and
`R_n → ∞`.  This is the size part of the condition `form_mem_and_le` of
`Label.AreSmallOld.IsWilsonTailArgumentAt`. -/
theorem AdmissibleConstants.eventually_spacing_mul_norm_bodyThirdField_le {L : ℕ}
    (a : AdmissibleConstants) (W : LocalisationWalkConstants L) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ γ₀ in 𝓝[>] (0 : ℝ), ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ}, S.IsAdmissible a ĝ → S.L = L →
      ĝ S.k ≤ γ₀ → ∀ {hL : 28 ≤ S.L} {𝔫 : StageNumbers S.toCubeSystem G} {n : ℕ}
      {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
      {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {X : Finset (S.pi n ℓ.ord_le).Idx}, X ∈ 𝒳 →
      ∀ {R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s κ γ α : ℝ}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
        {E : Label.ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ} {𝔓 : PairFrame N S.size}
        {f : Finset (S.pi n ℓ.ord_le).Idx → ComponentFields S.toCubeSystem n P.toOperationParams G}
        {τ : ℓ.ChainParameters} {𝔣 : Label.ChainFrames N S.size} {F F₃ F₂ : GField G S.size},
      E.IsSupplied W γ → h𝒳.AreRealBodyFields hL 𝔫 R s X 𝒵 E 𝔓 f τ 𝔣 F →
      h𝒳.AreBodyConfigsReal hL 𝔫 R s X 𝒵 f F.toConfig (h𝒳.bodyThirdField hL 𝔫 R s X 𝒵 E 𝔓 f τ 𝔣)
        (h𝒳.bodySecondField hL 𝔫 R s X 𝒵 E 𝔓 f τ 𝔣) (h𝒳.bodyFirstField hL 𝔫 R s X 𝒵 E 𝔓 τ)
          F₃ F₂ α →
      ∀ b ∈ bondsIn (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1),
        S.spacing n * ‖h𝒳.bodyThirdField hL 𝔫 R s X 𝒵 E 𝔓 f τ 𝔣 b.1 b.2‖ ≤ c := by
  filter_upwards [a.eventually_mul_exp_neg_mul_R_le (B := W.chainFieldConst)
    (half_pos W.rates.δ₅_pos) hc] with γ₀ h S ĝ hS hSL hg hL 𝔫 n ℓ P 𝒳 h𝒳 X hX R s κ γ α 𝒵 E 𝔓 f τ
      𝔣 F F₃ F₂ hE hF hC b hb
  exact ((hF.areBodyFormsSmall hX hSL hE hC).form₁ b hb).trans (h hS hg n ℓ.ord_le)

/-- **The bound of the terms of the cubes of (K4) outside the inner part of a component** (Core,
`prop:lumped-real`, the bound of `ω'_T`), at the pair with the first entry `V` and at the forms
`𝐇₁`, `𝐇₂`, `𝐇₃`, with the constants `A`, `δ₂`, `δ₅`, `a_⋆` and `t`: for a union `Y` of cubes of the
body with `Y^{∼1} ⊆ 𝖻_X` which does not meet `X`, and a weight `w` with values in `[0, 1]` of
plaquettes based in `Y`,

`|-A(g''(·)⁻² w, c₁) + g_n⁻² A(w, c₃^full)| ≤
  A g_n⁻² 𝒩 (a_⋆² e^{-δ₂MR_n/8} + a_⋆ e^{-½δ₅MR_n}) + 3 β 𝒩 t²`, `𝒩 = ∑_{x ∈ Y} (a₀/a_n)⁴`,

for a separated label with the cut-offs `φ` and couplings with `|g_{n-1}⁻² - g_n⁻²| ≤ β`. -/
def Label.AreSmallOld.HasWilsonBodyOuterBound {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
    (V : Config N C.size)
    (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
    (H₁ H₂ H₃ : Form1 N C.size) (A δ₂ δ₅ aStar t : ℝ) : Prop :=
  ∀ {g : ℕ → ℝ} {β : ℝ} {φ : ℕ → Site C.size → ℝ}, ℓ.Separated → ℓ.AreCutoffs φ →
    |(g (n - 1) ^ 2)⁻¹ - (g n ^ 2)⁻¹| ≤ β →
  ∀ {Y : Finset (Site C.size)}, (C.pi n ℓ.ord_le).enlargeSites 1 Y ⊆ ℓ.bodyDomain X 0 →
    Disjoint Y ((C.pi n ℓ.ord_le).unionSites X) →
  ∀ {w : Site C.size × Fin 4 × Fin 4 → ℝ},
    (∀ p, p.2.1 < p.2.2 → w p ≠ 0 → p.1 ∈ Y ∧ w p ∈ Set.Icc (0 : ℝ) 1) →
    ‖-plaquetteAction (fun p ↦ invCouplingSq g φ n p.1 * w p)
          (h𝒳.bodyConfig hL 𝔫 R s X 𝒵 V f H₁ H₂ H₃) +
        ((g n ^ 2)⁻¹ : ℝ) * plaquetteAction w (h𝒳.fullConfig hL 𝔫 X 𝒵 V)‖ ≤
      A * ((g n ^ 2)⁻¹ * (∑ _x ∈ Y, (C.spacing 0 / C.spacing n) ^ 4) *
        (aStar ^ 2 * Real.exp (-(δ₂ / 8 * (C.M * C.R n))) +
          aStar * Real.exp (-(δ₅ / 2 * (C.M * C.R n))))) +
      3 * β * (∑ _x ∈ Y, (C.spacing 0 / C.spacing n) ^ 4) * t ^ 2

namespace MinimiserConstants

variable {r : ℝ} {L : ℕ}

/-- **The bound of `ω'_T` at a real pair with the hypotheses of the Wilson tail** (Core,
`prop:lumped-real`): for `a_⋆` small and then `γ` small, at every order of every admissible system,
the terms of the cubes of (K4) outside `X^{∼1}` have the bound
`Label.AreSmallOld.HasWilsonBodyOuterBound` at the fields of the chain of the body, if at these
fields the hypotheses of `lem:wilson-tail` hold (`Label.AreSmallOld.HasWilsonTailAt`), with those on
the centres and the links of the body (`Label.AreSmallOld.HasRealBodyLinks`), and if the fields are
defined at the pair (`Label.AreSmallOld.AreRealBodyFields`). -/
theorem exists_hasWilsonBodyOuterBound_of_hasWilsonTailAt (hr : G.IsLogRadius r) (hG : G.LieInput)
    (W : LocalisationWalkConstants L) :
    ∃ cd : ℝ, 0 < cd ∧ ∀ K : MinimiserConstants G r L, ∃ Cs : ℝ, 1 ≤ Cs ∧
    ∀ {Q : LocalisedBackgroundConstants} {cA : ℝ}, Cs ≤ Q.Cs → 0 < cA → ∃ A : ℝ, 0 ≤ A ∧
    ∀ {eMc : ℕ} {Kd : BackgroundFieldNumbers}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.TwoMinimisersComparison hr hG eMc Kd Q → K.TwoAveragesComparison hr hG eMc Kd Q cA →
    ∃ a₀ > (0 : ℝ), ∀ {aStar : ℝ}, 0 < aStar → aStar ≤ a₀ →
    ∀ a : AdmissibleConstants, ∃ γ₀ > (0 : ℝ),
    ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ}, S.IsAdmissible a ĝ → ĝ S.k ≤ γ₀ →
    ∀ {hL : 28 ≤ S.L} {𝔫 : StageNumbers S.toCubeSystem G}, 𝔫.MinimiserSetting K hr hG eMc →
    ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
      {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {X : Finset (S.pi n ℓ.ord_le).Idx}, X ∈ 𝒳 → P.aStar = aStar →
    ∀ {R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
      {f : Finset (S.pi n ℓ.ord_le).Idx →
        ComponentFields S.toCubeSystem n P.toOperationParams G}
      {κ γ : ℝ} {E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ}, E.IsSupplied W γ →
    ∀ {𝔓 : PairFrame N S.size} {τ : ℓ.ChainParameters} {𝔣 : ChainFrames N S.size}
      {F : GField G S.size}, h𝒳.AreRealBodyFields hL 𝔫 R s X 𝒵 E 𝔓 f τ 𝔣 F →
    ∀ {H₁ H₂ H₃ : Form1 N S.size}, H₁ = h𝒳.bodyThirdField hL 𝔫 R s X 𝒵 E 𝔓 f τ 𝔣 →
      H₂ = h𝒳.bodySecondField hL 𝔫 R s X 𝒵 E 𝔓 f τ 𝔣 →
      H₃ = h𝒳.bodyFirstField hL 𝔫 R s X 𝒵 E 𝔓 τ →
    ∀ {d b t : ℝ}, d ≤ cd → h𝒳.HasWilsonTailAt hL 𝔫 R s X 𝒵 F f H₁ H₂ H₃ b t →
      h𝒳.HasRealBodyLinks hL 𝔫 R s X 𝒵 f H₁ H₂ H₃ F d (P.aStar / S.L ^ 2) →
      h𝒳.HasWilsonBodyOuterBound hL 𝔫 R s X 𝒵 F.toConfig f H₁ H₂ H₃ A Q.δ₂ W.rates.δ₅ aStar t := by
  obtain ⟨cd, hcd, K₁, hK₁, H⟩ :=
    exists_norm_wilsonBodyOuter_le_of_hasWilsonTailAt (N := N) hr hG L
  refine ⟨cd, hcd, fun K ↦ ?_⟩
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := H K
  refine ⟨Cs, hCs, fun {Q cA} hCsQ hcA ↦ ?_⟩
  obtain ⟨A, hA, Ko, hKo, c₀, hc₀, H⟩ := H Q hcA
  have hKW := W.chainFieldConst_nonneg
  have hδ₅ : 0 < W.rates.δ₅ / 2 := by
    change 0 < W.δ / 4 / 2 / 2
    have := W.δ_pos
    positivity
  have hδ₂ : 0 < Q.δ₂ / 8 := by have := Q.δ₂_pos; positivity
  refine ⟨A * (1 + Ko + Ko * K₁ * W.chainFieldConst), by positivity, ?_⟩
  intro eMc Kd hMc hmin hav
  obtain ⟨a₀, ha₀, hnum⟩ := exists_isWilsonTailNumbers hr K Q Kd eMc hCsQ hcs
  refine ⟨min a₀ c₀, lt_min ha₀ hc₀, fun {aStar} ha hale a ↦ ?_⟩
  obtain ⟨haa₀, hac₀⟩ := le_min_iff.1 hale
  -- the smallness of `K₁h` and of `b_out` for `γ` small
  obtain ⟨γ₀, hγ₀, h₁, h₂, h₃⟩ := (eventually_mem_nhdsWithin.and
    ((a.eventually_mul_exp_neg_mul_R_le (B := K₁ * W.chainFieldConst) hδ₅ hc₀).and
      ((a.eventually_mul_exp_neg_mul_R_le (B := Ko * (K₁ * W.chainFieldConst)) hδ₅
        (half_pos ha)).and
          (a.eventually_mul_exp_neg_mul_R_le (B := Ko * aStar) hδ₂
            (half_pos ha))))).exists
  refine ⟨γ₀, hγ₀, ?_⟩
  intro S ĝ hS hg hL 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 X hX hPa R s 𝒵 f κ γ E hE 𝔓 τ 𝔣 F hF H₁ H₂ H₃ e₁ e₂ e₃
    d b t hd hW hlinks g β φ hsep hφ hβ Y hY hYX w hw
  subst hPa e₁ e₂ e₃
  have hn := ℓ.ord_le
  have h₁ := h₁ hS hg n hn
  have h₂ := h₂ hS hg n hn
  have h₃ := h₃ hS hg n hn
  have hrate : Q.δ₂ * S.M * S.R n / 8 = Q.δ₂ / 8 * (S.M * S.R n) := by ring
  have hnum := hnum (a := P.aStar) h𝔫.L_eq hL h𝔫.R₂_mul_M₁_le h𝔫.cubeTest_M₁_pos h𝔫.eMc_le_eM₂ ha.le
    haa₀
  have hLpos : (0 : ℝ) < L := by exact_mod_cast K.L_pos
  obtain ⟨F₃, F₂, hl⟩ := hlinks.exists_areBodyLinksReal
  have key := H 𝔫 h𝔫 hMc hmin hav (a := P.aStar) (α := P.aStar / S.L ^ 2)
    (h := W.chainFieldConst * Real.exp (-(W.rates.δ₅ / 2 * (S.M * S.R n))))
    (hnum.mono_aStar ha.le le_rfl (by rw [hrate]; linarith))
    (hnum.mono_aStar ha.le le_rfl ha.le) hac₀ le_rfl (by positivity)
    (by rw [h𝔫.L_eq]; exact (mul_div_cancel₀ _ (by positivity)).le) (by positivity)
    (by rw [← mul_assoc]; exact h₁) h𝒳 hsep hφ hβ (hlinks.centres.mono hd) hl
    (hF.areBodyFormsSmall hX h𝔫.L_eq hE hl.toAreBodyConfigsReal) hW hY hYX hw
  refine key.trans (add_le_add_left ?_ _)
  rw [hrate]
  have hcount : 0 ≤ (g n ^ 2)⁻¹ * ∑ _x ∈ Y, (S.spacing 0 / S.spacing n) ^ 4 := by positivity
  set e₂ := Real.exp (-(Q.δ₂ / 8 * (S.M * S.R n)))
  set e₅ := Real.exp (-(W.rates.δ₅ / 2 * (S.M * S.R n)))
  have he₂ : 0 ≤ e₂ := Real.exp_nonneg _
  have he₅ : 0 ≤ e₅ := Real.exp_nonneg _
  rw [mul_assoc A]
  refine mul_le_mul_of_nonneg_left ?_ hA
  refine (mul_le_mul_of_nonneg_left ?_ hcount).trans_eq (mul_left_comm _ _ _)
  have hu : 0 ≤ P.aStar * e₅ := by positivity
  have hv : 0 ≤ P.aStar ^ 2 * e₂ := by positivity
  have hKK : 0 ≤ Ko * K₁ * W.chainFieldConst := by positivity
  nlinarith [mul_nonneg hKK hv, mul_nonneg (zero_le_one.trans hKo) hu]

/-- **The bound of `ω'_T` at the real pairs of the constructions** (Core, `prop:lumped-real`): for
the numbers of `lem:component-hypotheses`(ii) (`MinimiserConstants.IsWilsonTailBound`, which hold by
`MinimiserConstants.exists_isWilsonTailConstants`) with centres of the body whose polydiscs have at
most the size `c_d`, and for `a_⋆` small and then `γ` small: let `U` be the restriction to
`Y ⊇ 𝖻_X^{∼2}` of a gauge field `U₀`, with centres of the body formed at `U₀`.  Then at every real
pair over `U` with the explicit conditions of `𝔈_n(Y; θρ)`, at which the fields of the chain of the
body are defined (`Label.AreSmallOld.AreRealBodyFields`) and satisfy the conditions of
`lem:argument-admissible` (`Label.AreSmallOld.IsWilsonTailArgumentAt`), the terms of the cubes of
(K4) outside `X^{∼1}` have the bound `Label.AreSmallOld.HasWilsonBodyOuterBound`, with
`t = 2L²B₃a_⋆`.

`Label.AreSmallOld.IsWilsonTailArgumentAt` still contains the bound `a_n‖𝐇₁‖ ≤ c` on the bonds of
`𝖻_X ∖ X^{∼1}`, which `lem:wilson-tail` uses.  The bound of `ω'_T` over the chain uses of
this condition only that `𝐇₁` has its values in `𝔤`.  So that no size of a form is a hypothesis
holds for the bound (`exists_hasWilsonBodyOuterBound_of_hasWilsonTailAt`), not for the whole list of
the conditions here. -/
theorem exists_hasWilsonBodyOuterBound_of_isWilsonTailBound (hr : G.IsLogRadius r)
    (hG : G.LieInput) (W : LocalisationWalkConstants L) :
    ∃ cd : ℝ, 0 < cd ∧ ∀ K : MinimiserConstants G r L, ∃ Cs : ℝ, 1 ≤ Cs ∧
    ∀ {Q : LocalisedBackgroundConstants} {cA : ℝ}, Cs ≤ Q.Cs → 0 < cA → ∃ A : ℝ, 0 ≤ A ∧
    ∀ {eMc : ℕ} {Kd' : BackgroundFieldNumbers}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.TwoMinimisersComparison hr hG eMc Kd' Q → K.TwoAveragesComparison hr hG eMc Kd' Q cA →
    ∃ a₀ > (0 : ℝ), ∀ {aStar : ℝ}, 0 < aStar → aStar ≤ a₀ →
    ∀ a : AdmissibleConstants, ∃ γ₀ > (0 : ℝ),
    ∀ {Kd : BackgroundFieldNumbers} {ν : FlowNumbers} {c₉ B₈ C₂₄ C₃ ϑ₁ aᵥ c : ℝ} {M : ℕ} {γ₁ : ℝ},
      aᵥ ≤ cd → K.IsWilsonTailBound hr hG Kd eMc ν c₉ B₈ C₂₄ C₃ ϑ₁ aᵥ aStar c a M γ₁ →
    ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ}, S.IsAdmissible a ĝ → S.M = M → ĝ S.k ≤ min γ₀ γ₁ →
    ∀ {hL : 28 ≤ S.L} {𝔫 : StageNumbers S.toCubeSystem G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports →
    ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
      {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {X : Finset (S.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}, P.aStar = aStar →
      P.depth = S.depth a ĝ n → (∀ i ≤ n, P.δ' i = a.opThreshold ĝ i) →
    ∀ {Y : Finset (Site S.size)}, ℓ.bodyDomain X 2 ⊆ Y → ∀ {U₀ : GField G S.size}
      {U : SupportField G Y}, SupportField.restrict Y U₀ = U →
    ∀ {R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {f : Finset (S.pi n ℓ.ord_le).Idx →
        ComponentFields S.toCubeSystem n P.toOperationParams G}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {εs t tΛ : ℝ}
      {Zr Zr₂ : MinimiserCentre G S.toScales},
      h𝒳.IsWilsonTailCentreAt hL 𝔫 R hX 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ √(ĝ n) εs t tΛ Zr Zr₂ U₀ →
    ∀ {κ γ : ℝ} {E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ}, E.IsSupplied W γ →
    ∃ (y₃ : FlowBase N S.toScales → Form1 N S.size → Form1 N S.size → Form1 N S.size)
      (k₃ : FlowBase N S.toScales → Form1 N S.size → Form1 N S.size → Site S.size →
        (Matrix (Fin N) (Fin N) ℂ)ˣ),
      h𝒳.IsFirstConfigMap hL 𝔫 (ℓ.bodyCubes X 2) (h𝒳.IsFirstAdmissible hL 𝔫 R
        (c₉ * (S.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) 𝒵.box Zr (𝒵.chainAt (f X)) hr c₉ B₈
          (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t √(ĝ n) ϑ₁) y₃ k₃ ∧
      ∀ {Ps : PairSpaceParams N S.toCubeSystem G} {Rρ : EvaluationRadii} {κ : ConstructionKind}
        {q : PairOn N Y} {𝔄₀ : Form1 N S.size},
        HasScaledConditions Ps (h𝒳.chainNewSeq hL).Ω Rρ κ n q U 𝔄₀ →
        (∀ i ≤ n, Rρ.ρ₀ i ≤ S.α₀ i) → (∀ i ≤ n, Rρ.ρ₁ i ≤ S.α₁ i) →
      ∀ {F : GField G S.size}, q.toConfig = F.toConfig →
      ∀ {𝔓 : PairFrame N S.size} {τ : ℓ.ChainParameters} {𝔣 : ChainFrames N S.size},
        h𝒳.AreRealBodyFields hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 f τ 𝔣 F →
      ∀ {H₁ H₂ H₃ : Form1 N S.size},
        H₁ = h𝒳.bodyThirdField hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 f τ 𝔣 →
        H₂ = h𝒳.bodySecondField hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 f τ 𝔣 →
        H₃ = h𝒳.bodyFirstField hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 τ →
        h𝒳.IsWilsonTailArgumentAt hL 𝔫 R (X := X) 𝒵 f K Kd ν c₉ B₈ hr C₂₄ C₃ ϑ₁ c √(ĝ n) t tΛ
          Zr Zr₂ k₃ F.toConfig H₁ H₂ H₃ →
        h𝒳.HasWilsonBodyOuterBound hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 F.toConfig f H₁ H₂ H₃ A
          Q.δ₂ W.rates.δ₅ aStar (2 * (L : ℝ) ^ 2 * K.B₃ * aStar) := by
  obtain ⟨cd, hcd, H⟩ := exists_hasWilsonBodyOuterBound_of_hasWilsonTailAt (N := N) hr hG W
  refine ⟨cd, hcd, fun K ↦ ?_⟩
  obtain ⟨Cs, hCs, H⟩ := H K
  refine ⟨Cs, hCs, fun hCsQ hcA ↦ ?_⟩
  obtain ⟨A, hA, H⟩ := H hCsQ hcA
  refine ⟨A, hA, fun hMc hmin hav ↦ ?_⟩
  obtain ⟨a₀, ha₀, H⟩ := H hMc hmin hav
  refine ⟨a₀, ha₀, fun ha hale a ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H ha hale a
  refine ⟨γ₀, hγ₀, ?_⟩
  intro Kd ν c₉ B₈ C₂₄ C₃ ϑ₁ aᵥ c M γ₁ haᵥ hbd S ĝ hS hSM hg hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa hdep
    hδ' Y hY U₀ U hU R f 𝒵 εs t tΛ Zr Zr₂ hZ κ γ E hE
  obtain ⟨hg₀, hg₁⟩ := le_min_iff.1 hg
  obtain ⟨y₃, k₃, hmap, hbd⟩ := hbd hS hSM hg₁ h𝔫 h𝔱 (hX := hX) hPa hdep hδ' hY hU hZ
  refine ⟨y₃, k₃, hmap, ?_⟩
  intro Ps Rρ κ q 𝔄₀ hq hρ₀ hρ₁ F hqF 𝔓 τ 𝔣 hF H₁ H₂ H₃ e₁ e₂ e₃ hA
  obtain ⟨htail, hlinks⟩ := hbd hq hρ₀ hρ₁ hqF hA
  exact H hS hg₀ h𝔫 hX hPa hE hF e₁ e₂ e₃ haᵥ htail hlinks

end MinimiserConstants

end CoreLean.WilsonLoop
