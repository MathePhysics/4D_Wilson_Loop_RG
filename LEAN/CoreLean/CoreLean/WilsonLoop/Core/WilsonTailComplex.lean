module

public import CoreLean.WilsonLoop.Core.AdmissibleStepNumbers
public import CoreLean.WilsonLoop.Core.WilsonPartNear
public import CoreLean.WilsonLoop.Core.WilsonTailComplexBound
public import CoreLean.WilsonLoop.Core.WilsonTailComplexBrackets
public import CoreLean.WilsonLoop.Core.WilsonTailCoupling

/-!
# The tail of the Wilson part at a complex pair — `lem:wilson-tail-complex`

The tail `T(P) = 𝖶_X(P; f; 1) - W^loc_X(P; f)` is the difference of the Wilson part of a component
and of its local part.  By the proof of `lem:wilson-tail` it consists of five brackets, each the
difference of the actions of two minimisers far from the places where their data differ, and of the
change of the coupling on the outer plaquettes.  At a complex pair the brackets are still
exponentially small, and the last term changes by at most a power of the coupling.

## Main definitions

* `CoreLean.WilsonLoop.Label.AreSmallOld.wilsonTail`: the tail `T(P)`.

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.wilsonTail_eq`: the five brackets and the coupling term.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_wilsonTail_sub_le`: the lemma, with the
  right side `wilsonTailComplexBound`, which tends to zero with `γ`
  (`AdmissibleConstants.exists_wilsonTailComplexBound_le`).

## References

* Core, `lem:wilson-tail-complex`, `lem:wilson-tail`, `lem:wilson-configurations`,
  `prop:wilson-local-complex`, `lem:label-data-complex`, `def:admissible`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The tail of the Wilson part of a component** (Core, `lem:wilson-tail-complex`):
`T(P) = 𝖶_X(P; f; 1) - W^loc_X(P; f)`, at a configuration `𝐔`, the fields `f` of the term and three
forms, for the cutoffs `φ` of the coupling function.  The local part is formed at the configurations
`c^{(0)}_X[𝐔]` and `U^r_0[𝐔]`, which read only the averages `M^n(𝐔)` in `X`, `e^{i𝔠}V` in the Core.
It has the change of the coupling on the inner plaquettes only
(`Label.localWilsonPartInner`), as in `prop:wilson-local-complex`. -/
def Label.AreSmallOld.wilsonTail {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (φ : ℕ → Site C.size → ℝ)
    (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG) (U : Config N C.size)
    (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
    (H₁ H₂ H₃ : Form1 N C.size) : ℂ :=
  h𝒳.wilsonPart hL 𝔫 R s X φ 𝒵 U f H₁ H₂ H₃ -
    ℓ.localWilsonPartInner X 𝔫.g φ (h𝒳.labelConfig hL 𝔫 R s hX 𝒵 U f) (𝒵.boxConfig 𝔫 R s X U)

/-- **The tail is the sum of the five brackets and of the coupling term of the outer plaquettes**
(Core, the proof of `lem:wilson-tail`), at every configuration. -/
theorem Label.AreSmallOld.wilsonTail_eq {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (φ : ℕ → Site C.size → ℝ)
    (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG) (U : Config N C.size)
    (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
    (H₁ H₂ H₃ : Form1 N C.size) :
    h𝒳.wilsonTail hL 𝔫 R s hX φ 𝒵 U f H₁ H₂ H₃ =
      ℓ.wilsonBrackets X 𝔫.g φ (h𝒳.bodyConfig hL 𝔫 R s X 𝒵 U f H₁ H₂ H₃) (h𝒳.fullConfig hL 𝔫 X 𝒵 U)
          (h𝒳.labelConfig hL 𝔫 R s hX 𝒵 U f) (𝒵.boxConfig 𝔫 R s X U) (𝒵.freeConfig 𝔫 X U) -
        ℓ.wilsonOuterCoupling X 𝔫.g φ (h𝒳.bodyConfig hL 𝔫 R s X 𝒵 U f H₁ H₂ H₃) :=
  h𝒳.wilsonPart_sub_localInner_eq hL 𝔫 R s X φ 𝒵 U f H₁ H₂ H₃ _

/-- The difference of two values `B - O`, each `O` compared with a common number. -/
private theorem norm_sub_sub_sub_le_add {E : Type*} [SeminormedAddCommGroup E] {b b' o o' z : E}
    {s s' t t' : ℝ} (hb : ‖b‖ ≤ s) (hb' : ‖b'‖ ≤ s') (ho : ‖o - z‖ ≤ t) (ho' : ‖o' - z‖ ≤ t') :
    ‖(b - o) - (b' - o')‖ ≤ s + s' + (t + t') := by
  rw [show b - o - (b' - o') = b - b' - ((o - z) - (o' - z)) by abel]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hb hb'))
    ((norm_sub_le _ _).trans (add_le_add ho ho')))

/-- The bounds of the brackets and of the coupling terms at the two pairs, together. -/
private theorem wilsonTail_sum_le {A Cm B a b w D β g E T s : ℝ} (hA : 0 ≤ A) (hCm : 1 ≤ Cm)
    (hB : 0 ≤ B) (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w) (hD : 1 ≤ D) (hβ : 0 ≤ β) (hg : 0 ≤ g)
    (hE : 0 ≤ E) (hT : 0 ≤ T) (hs : s = B * a) :
    A * (g * w + D * g * T) * (2 * (a + b)) ^ 2 * E +
        A * (g * w + D * g * T) * (2 * (a + b)) ^ 2 * E +
      (504 * ((D + 1) * β) * w * (Cm * b * (s + 160 * (Cm * b))) +
        504 * ((D + 1) * β) * w * (Cm * b * (s + 160 * (Cm * b)))) ≤
      max (8 * A) (1008 * Cm * (B + 160 * Cm)) * D * g * (w + T) * (a + b) ^ 2 * E +
        max (8 * A) (1008 * Cm * (B + 160 * Cm)) * (D + 1) * β * w * (a + b) * b := by
  subst hs
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have h₁ : A * (g * w + D * g * T) * (2 * (a + b)) ^ 2 * E +
      A * (g * w + D * g * T) * (2 * (a + b)) ^ 2 * E ≤
      8 * A * D * g * (w + T) * (a + b) ^ 2 * E := by
    have : g * w ≤ D * (g * w) := le_mul_of_one_le_left (by positivity) hD
    calc _ = 8 * A * (g * w + D * g * T) * (a + b) ^ 2 * E := by ring
      _ ≤ 8 * A * (D * (g * w) + D * g * T) * (a + b) ^ 2 * E := by gcongr
      _ = _ := by ring
  have h₂ : 504 * ((D + 1) * β) * w * (Cm * b * (B * a + 160 * (Cm * b))) +
      504 * ((D + 1) * β) * w * (Cm * b * (B * a + 160 * (Cm * b))) ≤
      1008 * Cm * (B + 160 * Cm) * (D + 1) * β * w * (a + b) * b := by
    have : B * a + 160 * (Cm * b) ≤ (B + 160 * Cm) * (a + b) := by
      nlinarith [mul_nonneg hB hb, mul_nonneg (zero_le_one.trans hCm) ha]
    calc _ = 1008 * Cm * ((D + 1) * β * w * b) * (B * a + 160 * (Cm * b)) := by ring
      _ ≤ 1008 * Cm * ((D + 1) * β * w * b) * ((B + 160 * Cm) * (a + b)) := by gcongr
      _ = _ := by ring
  refine (add_le_add h₁ h₂).trans (add_le_add ?_ ?_)
  · gcongr
    exact le_max_left _ _
  · gcongr
    exact le_max_right _ _

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers}

/-- **The tail of the Wilson part at a complex pair** (Core, `lem:wilson-tail-complex`):
`|T(P) - T(P₀)|` is at most `wilsonTailComplexBound`, for two pairs `P₀` and `P` as in
`lem:wilson-configurations`.

The order of the constants: the numbers `K`, `Kd` of `thm:minimiser` and
`lem:support-moved-minimiser`; a bound `ϱ` of the block size `M_c`; the numbers of `prop:free-data`,
`prop:box-general`, `prop:box-pair` and `lem:two-minimisers`(ii) at `M_c`; then `K_⋄`, `C` (`C₀`)
and the bound `a₀` of `a_⋆`, which therefore depend on `L` and `G` only; then `a_⋆` and the bound
`c_f` of the fields; the constants `a` of `def:admissible`, `M` and the bound `b` of the decrements;
and last `γ₀`.  "For `γ` small" is `ĝ_k ≤ γ₀`.

The hypotheses on the pairs are those of `lem:wilson-configurations`
(`MinimiserConstants.IsWilsonMoveConstants`): their bases have the same gauge field `U`, they
satisfy the explicit conditions of `def:evaluation-pairs` with the radii of the system, the centres
are formed at `U` and at real fields `f` of `X` of the size `c_f` with `r_⋄ = ĝ_n^{1/2}`, and `c₁`
is defined at both pairs.

* **The hypotheses of `lem:wilson-tail` hold at the base** `U` with vanishing forms and not at `P₀`:
  the data of `c₁` there are regular with the constant `2a_⋆` (`IsWilsonPartCentreAt`).  The others
  follow: the data of `c^{(0)}_X` are regular with `2a_⋆` by the same structure, those of
  `c₃^full`, `U^r_0` and `U_{n,X}` for `γ` small by (E1) and `prop:box-general`, and near the
  complement of `X` the five data agree by their definition, so that `b = 0`.  A consumer has the
  regularity from `lem:component-hypotheses`(ii) at the pair `(U, 0)`, whose conditions follow from
  those of `P₀` and `P`, or for which `P₀` itself is this pair.
* The plaquettes of `c₁` at the base are at most `2L²B₃a_⋆` in the units of the layers
  (`thm:minimiser`).  This is the number `t_X` of the bound, with the constant in `C₀`.  The Core
  uses here that `t_X` tends to zero; the factor `b₀` suffices.
* The rate is `δ₂/32` and the condition on `M_c` is `128 log L ≤ 27δ₂M_c`.  The brackets at complex
  data are bounded by their values at real data, by an estimate of a holomorphic function which
  keeps a quarter of the rate, in the place of `lem:two-moves-comparison`.
* The tests use the mean transports, as in the construction.

The proof: `Label.AreSmallOld.wilsonTail_eq` splits the tail at each pair.  The five brackets are
small at each pair by itself (`HasSupportMovedMinimiser.exists_norm_wilsonBrackets_centred_le`, with
`ε = 2(a_⋆ + b₀)`).  The coupling term at each pair is compared with that at the centre of `c₁`,
which is the same for both (`HasWilsonPartMoves.norm_wilsonOuterCoupling_sub_le`).  The number `C_s`
of `lem:two-minimisers` has a lower bound in the brackets, and can be enlarged
(`LocalisedBackgroundConstants.withCs`). -/
theorem HasSupportMovedMinimiser.exists_norm_wilsonTail_sub_le [ConnectedSpace G.carrier]
    (hL28 : 28 ≤ L) (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ ϱ : ℝ, ∀ {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → 0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      ∀ {Kd' : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants},
      K.TwoMinimisersComparison hr hG eMc Kd' Q →
      128 * Real.log L ≤ 27 * Q.δ₂ * (L : ℝ) ^ eMc →
      ∃ Kc C₀ a₀ : ℝ, 1 ≤ Kc ∧ 0 ≤ C₀ ∧ 0 < a₀ ∧ ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ →
      ∃ cf : ℝ, 0 < cf ∧ ∀ (a : AdmissibleConstants) (M : ℕ) (b : ℝ), ∃ γ₀ > (0 : ℝ),
      ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ}, S.IsAdmissible a ĝ → S.M = M → ĝ S.k ≤ γ₀ →
      ∀ {hL : 28 ≤ S.L} {𝔫 : StageNumbers S.toCubeSystem G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
        {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {X : Finset (S.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳},
      𝔫.HasSystemNumbers n → P.aStar = aStar → P.depth = S.depth a ĝ n →
      ℓ.Separated → ∀ {φ : ℕ → Site S.size → ℝ}, ℓ.AreCutoffs φ →
      ∀ {β : ℝ}, β ≤ b → (∀ i, P.oldOrder n ≤ i → i ≤ n →
        |(S.coupling (i - 1) ^ 2)⁻¹ - (S.coupling i ^ 2)⁻¹| ≤ β) →
      ∀ {Y : Finset (Site S.size)}, ℓ.bodyDomain X 2 ⊆ Y → ∀ {U : SupportField G Y}
        {R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {f : Finset (S.pi n ℓ.ord_le).Idx →
          Label.ComponentFields S.toCubeSystem n P.toOperationParams G}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG},
      h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ √(ĝ n) (2 * aStar) (U.extend 1) →
      (∀ i (hi : i ≤ S.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
        (f X).box i b ∈ G.lie ∧ ‖(f X).box i b‖ ≤ cf) →
      (∀ m hm, ‖(f X).starForms ℓ X m hm‖ ≤ cf) →
      ∀ {βd Br : ℝ} {bd : LayerBounds} {q₀ : PairOn N Y} {A₀ : Form1 N S.size}
        {F₀ : SecondEntryForms N S.size},
      IsLayerPairRep S.toCubeSystem G βd Br (h𝒳.chainNewSeq hL).Ω n bd q₀ U A₀ F₀ →
      (∀ i ≤ n, bd.plaq i ≤ S.α₀ i) → (∀ i ≤ n, bd.form i ≤ S.α₁ i) →
      ∀ {βd' Br' : ℝ} {bd' : LayerBounds} {q : PairOn N Y} {A' : Form1 N S.size}
        {F : SecondEntryForms N S.size},
      IsLayerPairRep S.toCubeSystem G βd' Br' (h𝒳.chainNewSeq hL).Ω n bd' q U A' F →
      (∀ i ≤ n, bd'.plaq i ≤ S.α₀ i) → (∀ i ≤ n, bd'.form i ≤ S.α₁ i) →
      ∀ {H₁ H₂ H₃ H₁' H₂' H₃' : Form1 N S.size},
      h𝒳.IsBodyConfigDefined hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 f q₀.toConfig H₁ H₂ H₃ →
      h𝒳.IsBodyConfigDefined hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 f q.toConfig H₁' H₂' H₃' →
      ‖h𝒳.wilsonTail hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hX φ 𝒵 q.toConfig f H₁' H₂' H₃' -
          h𝒳.wilsonTail hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hX φ 𝒵 q₀.toConfig f H₁ H₂ H₃‖ ≤
        wilsonTailComplexBound S.toCubeSystem P n C₀ Q.δ₂ C₂₄ Kc (S.coupling n) β
          (ℓ.wilsonCount P.toOperationParams X
            (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc) √(ĝ n) := by
  obtain ⟨c₁, C₁, ϱ₁, Bs, bs, hc₁, hC₁, -, hbs, HB⟩ := hS.exists_norm_wilsonBrackets_centred_le hK
  obtain ⟨δ, ϱ₂, hδ, HM⟩ := hS.exists_isWilsonPartNear hK hL28
  refine ⟨max ϱ₁ ϱ₂, ?_⟩
  intro eMc c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ hMc hϱ hc hb hc₁₀' hc₁₄ hC₂₄ hbox Kd' Q hcomp hlog
  obtain ⟨hϱ₁, hϱ₂⟩ := max_le_iff.1 hϱ
  have hC₂₄' : 0 ≤ C₂₄ := zero_le_one.trans hC₂₄
  obtain ⟨Kc, Cm, Cτ, c₀, hKc, hCm, hCτ, hc₀, HM⟩ := HM hMc hϱ₂ hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  obtain ⟨A, hA, HB⟩ := HB (Q.withCs Bs)
  obtain ⟨a₁, ha₁, HN⟩ := K.exists_isWilsonTailNumbers hr (Q.withCs Bs) Kd' eMc
    (le_max_right Q.Cs Bs) hbs
  have hB₃ := K.B₃_nonneg
  set Bp : ℝ := √N * (2 * (L : ℝ) ^ 2 * K.B₃) with hBp
  have hBp₀ : 0 ≤ Bp := by positivity
  -- the bound of `ε = 2(a_⋆ + b₀)`
  obtain ⟨e₁, he₁, he₁c, he₁a⟩ : ∃ e > (0 : ℝ), e ≤ c₁ ∧ C₁ * e ≤ a₁ :=
    ⟨min c₁ (a₁ / C₁), by positivity, min_le_left _ _, by
      rw [← le_div_iff₀' (by positivity)]; exact min_le_right _ _⟩
  refine ⟨Kc, max (8 * A) (1008 * Cm * (Bp + 160 * Cm)), min (c₀ / 2) (min (e₁ / 4)
    (1 / (512 * (Bp + 1)))), hKc, by positivity, by positivity, fun aStar ha ha₀ ↦ ?_⟩
  obtain ⟨ha₀₁, ha₀₂, ha₀₃⟩ : aStar ≤ c₀ / 2 ∧ aStar ≤ e₁ / 4 ∧ aStar ≤ 1 / (512 * (Bp + 1)) := by
    simpa only [le_min_iff] using ha₀
  obtain ⟨c₁₀'', cf, h₁₀, hcf, HM⟩ := HM aStar ha (by linarith)
  refine ⟨cf, hcf, fun a M b ↦ ?_⟩
  -- the couplings
  obtain ⟨γ₁, hγ₁, Hsm⟩ := a.exists_isWilsonPartMoveSmall (L := L) (by omega) M
    (c := min cf (min (e₁ / 4) (1 / (8193 * Cm)))) h₁₀ (by positivity) hKc hC₂₄' hδ
    (zero_le_one.trans Kd.one_le_Cd) c₀ Cτ a.Cα₀ a.q₀ a.Cα₁ a.q₁
  obtain ⟨γ₂, hγ₂, hαle, Hcp⟩ := (eventually_mem_nhdsWithin.and (a.eventually_α₀_le_and_α₁_le.and
    (a.eventually_wilsonTail_couplings (by omega : 1 < L) b))).exists
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, ?_⟩
  intro S ĝ hSa hSM hg hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hsys hPa hdep hsep φ hφ β hβb hβ Y hY U R f 𝒵 h𝒵
    hB hAf βd Br bd q₀ A₀ F₀ hq₀ hbα hbτ βd' Br' bd' q A' F hq hbα' hbτ' H₁ H₂ H₃ H₁' H₂' H₃' hdef₀
    hdef
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  obtain ⟨hg₁, hg₂⟩ := le_min_iff.1 hg
  have hn := ℓ.ord_le
  obtain ⟨hdep', hγ'⟩ := Hcp hSa hg₂ rfl n hn
  replace hαle := hαle hSa hg₂ n hn
  have hXs := h𝒳 X hX
  have hsm := Hsm hSa rfl hSM hg₁ P.toOperationParams n hn hdep (εs := 2 * aStar) (by positivity)
    (by linarith) (S.α₀_pos n hn).le (hSa.α₀_eq n hn).le (S.α₁_pos n hn).le (hSa.α₁_eq n hn).le
  -- the size `b₀` of the moves
  have hrd : 0 < √(ĝ n) := hsm.rc_pos
  set b₀ := labelMoveSize S.toCubeSystem P.toOperationParams Kc C₂₄ √(ĝ n)
  have hxb : (1 + C₂₄ * (S.M : ℝ) ^ 7) * √(ĝ n) ≤ b₀ := le_labelMoveSize hKc hC₂₄' hrd.le
  have hb₀ : 0 < b₀ := lt_of_lt_of_le (by positivity) hxb
  obtain ⟨-, hb₀e, hb₀m⟩ : b₀ ≤ cf ∧ b₀ ≤ e₁ / 4 ∧ b₀ ≤ 1 / (8193 * Cm) := by
    simpa only [le_min_iff] using hsm.labelMoveSize_le
  -- the configurations at the two pairs
  have hsm' : IsWilsonPartMoveSmall S.toCubeSystem n P.toOperationParams c₁₀'' cf c₀ Kc C₂₄ Cτ δ
      Kd.Cd √(ĝ n) (2 * aStar) √(ĝ n) (S.α₀ n) (S.α₁ n) :=
    { hsm.toIsWilsonMoveSmall.mono (min_le_left _ _) le_rfl, hsm with }
  obtain ⟨hreg, hm₀⟩ := HM h𝔫 h𝔱 hPa hsm' le_rfl hY h𝒵 hB hAf hq₀
    (fun i hi ↦ (hbα i hi).trans (hαle i hi).1) fun i hi ↦ (hbτ i hi).trans (hαle i hi).2
  obtain ⟨-, hm⟩ := HM h𝔫 h𝔱 hPa hsm' le_rfl hY h𝒵 hB hAf hq
    (fun i hi ↦ (hbα' i hi).trans (hαle i hi).1) fun i hi ↦ (hbτ' i hi).trans (hαle i hi).2
  replace hm₀ := hm₀ hdef₀
  replace hm := hm hdef
  -- the numbers of the brackets
  set ε := 2 * (aStar + b₀) with hεdef
  have hε : 0 < ε := by positivity
  have hεe : ε ≤ e₁ := by linarith
  have hεa : 2 * aStar ≤ ε := by linarith
  have hεb : 2 * (C₂₄ * (S.M : ℝ) ^ 7 * √(ĝ n)) ≤ ε := by linarith
  have hnum := HN (C := S.toCubeSystem) (M₁ := K.M₁) (a := C₁ * ε) rfl hL h𝔫.R₂_mul_M₁_le
    (h𝔫.M₁_eq ▸ h𝔫.cubeTest_M₁_pos) h𝔫.eMc_le_eM₂ (by positivity)
    ((mul_le_mul_of_nonneg_left hεe (by linarith)).trans he₁a)
  have hj (x : Site S.size) := ((ℓ.labelSeqOn 𝔫.toBoundaryParams
    (ℓ.bodyDomain X 0)).toDomSeq.mem_iff x _).2 le_rfl
  have hβ' : ∀ i, P.oldOrder n ≤ i → i ≤ n →
      |(𝔫.g (i - 1) ^ 2)⁻¹ - (𝔫.g i ^ 2)⁻¹| ≤ β := fun i hi hin ↦ by
    rw [hsys.g_eq i hin, hsys.g_eq (i - 1) (by omega)]
    exact hβ i hi hin
  have hβ₀ : 0 ≤ β := (abs_nonneg _).trans (hβ n hXs.oldOrder_lt.le le_rfl)
  -- the brackets at one pair
  have hbr {U' : Config N S.size} {J₁ J₂ J₃ : Form1 N S.size}
      (h : h𝒳.IsWilsonPartNear hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hX 𝒵 f K Kd _ _ ε (U.extend 1) U'
        J₁ J₂ J₃) :=
    HB h𝔫 (hcomp.withCs Bs) hϱ₁ hε (hεe.trans he₁c) hnum hlog hsep hφ
      (hSa.stepNumbers.of_ref_le (hSa.ref_pos le_rfl) fun i hi ↦ hSa.ref_mono hi le_rfl) hsys.g_eq
      hβ (hdep ▸ hdep') (hγ'.trans (Real.exp_le_exp.2 (by linarith))) h𝒵 h _
      (fun x ↦ DomainSeq.le_of_mem_Ω (DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)) (hj x))
      fun x _ ↦ ℓ.le_sc_iff.2 (DomainSeq.localisedSeq_Ω_subset _ (hj x))
  -- the coupling term at one pair, against the centre
  have ht : Cm * b₀ < 1 / 8192 := by
    rw [le_div_iff₀ (by positivity)] at hb₀m
    linarith
  have hαs : √N * (2 * (S.L : ℝ) ^ 2 * K.B₃ * aStar) ≤ 1 / 512 := by
    rw [le_div_iff₀ (by positivity)] at ha₀₃
    calc _ = Bp * aStar := by rw [hBp]; ring
      _ ≤ _ := by linarith
  have hcp {U' : Config N S.size} {J₁ J₂ J₃ : Form1 N S.size}
      (h : h𝒳.HasWilsonPartMoves hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hX 𝒵 f (Cm * b₀) U' J₁ J₂ J₃) :=
    h.norm_wilsonOuterCoupling_sub_le hsep hφ hβ' (by positivity) ht (by positivity) hαs
      fun p hp _ _ ↦ h𝒵.plaqDev_field₁_le h𝔫 hMc ha.le
        (by linarith [hnum.two_mul_le_a₁v, le_mul_of_one_le_left hε.le hC₁]) hreg.body p hp
  -- the two pairs
  rw [Label.AreSmallOld.wilsonTail_eq, Label.AreSmallOld.wilsonTail_eq]
  refine (norm_sub_sub_sub_le_add (hbr (hm.2 hεa hεb)) (hbr (hm₀.2 hεa hεb)) (hcp hm.1)
    (hcp hm₀.1)).trans ?_
  have hw : 0 ≤ ℓ.wilsonCount P.toOperationParams X
      (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc := by
    unfold Label.wilsonCount
    positivity
  rw [wilsonTailComplexBound, hPa, hsys.g_eq n le_rfl]
  exact wilsonTail_sum_le hA hCm hBp₀ ha.le hb₀.le hw (by exact_mod_cast P.one_le_depth) hβ₀
    (by positivity) (by positivity) (by positivity) (by rw [hBp]; ring)

end CoreLean.WilsonLoop
