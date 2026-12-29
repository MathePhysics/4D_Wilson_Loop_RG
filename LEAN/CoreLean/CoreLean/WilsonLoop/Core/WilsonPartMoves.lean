module

public import CoreLean.WilsonLoop.Core.BodyConfigMove
public import CoreLean.WilsonLoop.Core.WilsonConfigurationsTwoPairs

/-!
# The configurations of the Wilson part at two pairs — `lem:wilson-configurations`

Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:wilson-configurations`: let `P₀` and `P` be
pairs whose bases have the same gauge field `U`, and let the configurations of the Wilson part of a
component `X` be defined at both.  Then each of them at `P` is a move `(e^{ia₀A}c)^w` of its value
`c` at `P₀`, with `a_i‖A(x)‖ + ‖w(x) - 1‖ ≤ C_m b₀` at the sites `x` of the layer `i` of its
sequence which lie within `(7/4)MR_na_n` of `X` and in its domain.

The configurations are the four of `Core/WilsonConfigurationsTwoPairs.lean`, `U_{n,X}(M^n(𝐔))`,
`c₃^full`, `U^r_0[𝐔]` and `c^{(0)}_X[𝐔]`, and `c₁[𝐔; f; 1]` of `Core/BodyConfigMove.lean`.  At each
pair they are smooth moves of the fields of centres at a gauge field `U₀` which continues `U`
(`HasWilsonPartMoves`), and two such moves give the move from `P₀` to `P` (`AreWilsonPartMoves`).

## The statement against the Core

* The pairs of `𝔈_n(Y; θρ)` enter by their explicit conditions (`IsWilsonPairOver`).  That `P₀` is
  real is not used, nor its averages.
* "Defined" is a hypothesis for `c₁` only: the definedness at the two pairs, and the regularity of
  the data of its centre at `U₀`.  For the other four it is a conclusion.
* The centres are formed at any gauge field `U₀` of the torus which is `U` on the bonds of `Y`, as
  the chain of the body needs a field on the whole support `W⁺ ∪ 𝒵` of the new sequence.  In the
  Core it is the new background.
* "For `γ` small" is `IsWilsonPartMoveSmall`.
* For the first four the bound holds on their whole domains.  `c₁` is a move on its whole domain as
  well, with the bound of the Core near `X` and with the bound `2` elsewhere.
* The forms `𝐇₁`, `𝐇₂`, `𝐇₃` at which `c₁` is formed are arbitrary, and may be others at the two
  pairs.

## Main definitions

* `CoreLean.WilsonLoop.IsWilsonPartMoveSmall`: the smallness of the numbers.
* `CoreLean.WilsonLoop.Label.AreSmallOld.IsWilsonPartCentreAt`: the centres of the body, with that
  of `c₁`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.IsWilsonPairOver`: a pair over a gauge field, at which `c₁`
  is defined.
* `CoreLean.WilsonLoop.Label.AreSmallOld.HasWilsonPartMoves`: the five configurations are defined
  and are smooth moves of their centres.
* `CoreLean.WilsonLoop.Label.AreSmallOld.AreWilsonPartMoves`: the five configurations at one pair
  are moves of those at another.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_areWilsonPartMoves`:
  `lem:wilson-configurations`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_hasWilsonPartMoves`: the moves at one pair.
* `CoreLean.WilsonLoop.Label.AreSmallOld.IsWilsonCentreAt.exists_isWilsonPartCentreAt`: the centres
  exist where the regular data of `c₁` are regular.
* `CoreLean.WilsonLoop.IsLayerPairOver.ofConfig_zero`,
  `CoreLean.WilsonLoop.Label.AreSmallOld.isWilsonPairOver_ofConfig_zero`: the pair `(U, 0)` over the
  base satisfies the explicit conditions.

## References

* Core, `lem:wilson-configurations`, `def:wilson-part`, `def:chain-pair`, `lem:real-point`,
  `lem:label-data-complex`, `def:evaluation-pairs`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The smallness of the numbers of `lem:wilson-configurations` with `c₁`** (Core): the constant
`ε_⋆` of the regular data of `c₁` is at most `c₀`, and the outer bonds of its localisation, where
the rows are at most `C_dε_⋆`, do not matter near `X`: `C_dε_⋆e^{-δMR_n/16} ≤ b₀`.  In the Core the
exponential is smaller than every power of the coupling, as `R_n` is a power of its logarithm.  All
this holds for `γ` small (`AdmissibleConstants.exists_isWilsonPartMoveSmall`). -/
structure IsWilsonPartMoveSmall (C : CubeSystem) (n : ℕ) (P : OperationParams)
    (c₁₀ c c₀ Kc C₂₄ Cτ δ Cd ε εs rc α τ : ℝ) : Prop
    extends IsWilsonMoveSmall C n P c₁₀ c Kc C₂₄ Cτ ε rc α τ where
  /-- `ε_⋆` is not negative. -/
  star_nonneg : 0 ≤ εs
  /-- `ε_⋆` is small.  The bound `c₀` contains `1/(32(C_bC_d + 1))`, `C_b` the constant of a move
  from its centre, so that `c₁` is a move of a size at most `1/32` away from `X` as well, and the
  two moves compose.  For `ε_⋆ = 2a_⋆` this is a further upper bound of `a_⋆`. -/
  star_le : εs ≤ c₀
  /-- The outer bonds of the localisation of `c₁` do not matter near `X`. -/
  tail_le : Cd * εs * Real.exp (-(δ * (C.M * C.R n) / 16)) ≤ labelMoveSize C P Kc C₂₄ rc

omit [NeZero N] [CompactSpace G.carrier] in
/-- Restricting a gauge field already extended by the identity and then extending it again
recovers the configuration for any second entry (Core, `def:evaluation-pairs`). -/
@[simp] theorem PairOn.toConfig_ofConfig_extend {m : ℕ} [NeZero m] {Y : Finset (Site m)}
    (U : SupportField G Y) (J : Form1 N m) :
    (PairOn.ofConfig Y (U.extend 1).toConfig J).toConfig = (U.extend 1).toConfig := by
  funext μ x
  by_cases hb : (μ, x) ∈ bondsIn Y
  · exact PairOn.toConfig_ofConfig _ _ _ hb
  · simp [PairOn.toConfig, hb, GField.toConfig, SupportField.extend]

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The real pair `(U, 0)` over the base** (Core, `def:evaluation-pairs`,
`lem:wilson-tail-complex`). The plaquette and gauge conditions are inherited from the real part
of any representation. Both the moving field and the forms of the second entry can be zero.
This concerns only the explicit conditions, without a claim about the formation of the pair. -/
theorem IsLayerPairOver.ofConfig_zero {C : CubeSystem} {Ω : ℕ → Finset (Site C.size)} {n : ℕ}
    {Y : Finset (Site C.size)} {U : SupportField G Y} {α τ : ℕ → ℝ} {q : PairOn N Y}
    (h : IsLayerPairOver C G Ω n α τ U q) :
    IsLayerPairOver C G Ω n α 0 U (PairOn.ofConfig Y (U.extend 1).toConfig 0) := by
  obtain ⟨βd, Br, bd, A, F, hq, hα, -⟩ := h
  refine ⟨βd, Br, { bd with form := 0, size := 0 }, 0, 0, ?_, hα, fun _ _ ↦ le_rfl⟩
  refine
    { toHasLayerGauges := hq.toHasLayerGauges
      eq := fun b ↦ by simp [SupportField.extend_of_mem 1 U b.2]
      forms := SecondEntryForms.isFormOf_zero G _ _ Y
      J_mem := fun _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie
      plaq_le := hq.plaq_le
      plaq_pair_le := ?_
      size := fun _ _ ↦ SecondEntryForms.IsOfSizeOn.zero _ _ _ _ _ le_rfl
      form_mem := fun _ _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie
      form_le := fun _ _ _ _ _ ↦ by simp
      grad_le := fun _ _ _ _ _ _ _ ↦ by simp [Dfw, Ad] }
  intro m hm x μ ν hμν hp hx
  rw [PairOn.toConfig_ofConfig_extend]
  simpa only [coe_plaqDev] using hq.plaq_le m hm x μ ν hμν hp hx

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
  (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
  (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)

variable (X) in
/-- **A pair over the gauge field `U` at which `c₁` is defined** (Core, `lem:wilson-configurations`,
`def:evaluation-pairs`): the pair `q` on `Y` has the explicit conditions of `𝔈_n(Y; ·)` for the new
sequence with the base `U` and the bounds `α`, `τ` (`IsLayerPairOver`), and `c₁` is defined at it
and at the forms `𝐇₁`, `𝐇₂`, `𝐇₃`. -/
structure IsWilsonPairOver {Y : Finset (Site C.size)} (U : SupportField G Y) (α τ : ℕ → ℝ)
    (q : PairOn N Y) (H₁ H₂ H₃ : Form1 N C.size) : Prop where
  /-- The explicit conditions of the pair. -/
  isLayerPairOver : IsLayerPairOver C G (h𝒳.chainNewSeq hL).Ω n α τ U q
  /-- The configuration `c₁` is defined. -/
  defined : h𝒳.IsBodyConfigDefined hL 𝔫 R s X 𝒵 f q.toConfig H₁ H₂ H₃

variable {h𝒳 hL 𝔫 R s 𝒵 f} in
/-- Larger bounds of the plaquettes and of the forms. -/
theorem IsWilsonPairOver.mono {Y : Finset (Site C.size)} {U : SupportField G Y} {α τ α' τ' : ℕ → ℝ}
    {q : PairOn N Y} {H₁ H₂ H₃ : Form1 N C.size}
    (h : h𝒳.IsWilsonPairOver hL 𝔫 R s X 𝒵 f U α τ q H₁ H₂ H₃) (hα : ∀ i ≤ n, α i ≤ α' i)
    (hτ : ∀ i ≤ n, τ i ≤ τ' i) : h𝒳.IsWilsonPairOver hL 𝔫 R s X 𝒵 f U α' τ' q H₁ H₂ H₃ :=
  ⟨h.isLayerPairOver.mono hα hτ, h.defined⟩

variable {h𝒳 hL 𝔫 R s 𝒵 f} in
/-- **The Wilson pair at the real base** (Core, `lem:wilson-tail-complex`).
At any forms where `c₁` is defined at `U`, the pair `(U, 0)` is real and satisfies the same
explicit bounds as a pair over `U`, for nonnegative form bounds.  It has the gauge field of the
real point of `lem:real-point`, but in general not its second entry, which is the current of the
field for the pairs formed from a minimiser or a chain. -/
theorem isWilsonPairOver_ofConfig_zero {Y : Finset (Site C.size)} {U : SupportField G Y}
    {α τ : ℕ → ℝ} {q : PairOn N Y} {H₁ H₂ H₃ : Form1 N C.size}
    (hq : IsLayerPairOver C G (h𝒳.chainNewSeq hL).Ω n α τ U q) (hτ : ∀ i ≤ n, 0 ≤ τ i)
    (hd : h𝒳.IsBodyConfigDefined hL 𝔫 R s X 𝒵 f (U.extend 1).toConfig H₁ H₂ H₃) :
    (PairOn.ofConfig Y (U.extend 1).toConfig 0).IsReal G ∧
      h𝒳.IsWilsonPairOver hL 𝔫 R s X 𝒵 f U α τ (PairOn.ofConfig Y (U.extend 1).toConfig 0)
        H₁ H₂ H₃ := by
  refine ⟨fun b ↦ ⟨((U.extend 1) b.1.1 b.1.2).property, G.zero_mem_lie⟩, ?_⟩
  exact ⟨hq.ofConfig_zero.mono (fun _ _ ↦ le_rfl) hτ, by rwa [PairOn.toConfig_ofConfig_extend]⟩

/-- **The centres of the body at a gauge field `U`, with that of `c₁`** (Core,
`lem:wilson-configurations`, `def:chain-pair`): the chain is formed over `U`, with the data of the
label in `X` at `U`, and the regular data of `c₁` are regular with the constant `ε_⋆`.  The latter
is a part of the statement that `c₁` is defined at a pair over `U`.

The field `𝒵.chain.field₂`, whose averages are the data of `c₁` on the outer bonds of the
localisation, is free.  So the centre may have any regular data of this form which agree with
`𝖵^{(0)}[U]` on the inner bonds.  This is more general than the Core, whose regular data `𝖣₁^r` have
the averages of the second configuration at vanishing forms there. -/
structure IsWilsonPartCentreAt {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (Kd : BackgroundFieldNumbers) (c₉ B₈ ε εs : ℝ) (U : GField G C.size) : Prop
    extends h𝒳.IsWilsonCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε U where
  /-- The gauge field of the base is `U`. -/
  chain_base : 𝒵.chain.base = U
  /-- The data of the label in `X` are those of the centre of the label. -/
  chain_labelData : 𝒵.chain.labelData X =
    (h𝒳 X hX).realLabelData hL 𝔫 (𝒵.label X).data (𝒵.label X).coord 0
  /-- The data of `c₁` are regular. -/
  body_isRegularData : IsRegularData 𝔫.cubeTest.hr
    (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)) (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus)
      (bodyCentre 𝒳 𝔫 X 𝒵 f).data εs
  /-- The centre of `c₁` consists of these data and of their minimal configuration. -/
  body : (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).IsCentreAt 𝔫.cubeTest.hr
    𝔫.cubeTest.hG (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd εs
      (bodyCentre 𝒳 𝔫 X 𝒵 f).data (bodyCentre 𝒳 𝔫 X 𝒵 f)
  /-- Off `W⁺` the continuation of `c₁` is that of `c^{(0)}_X`: at the bonds of `X` with no end in
  `Ω₁` both are the prescribed datum of the layer zero (the convention after
  `def:successive-sequences`). -/
  body_field : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X), b ∉ bondsIn ℓ.supportPlus →
    b.2 ∉ ℓ.Ω 1 → b.2 + unit _ b.1 ∉ ℓ.Ω 1 → 𝒵.chain.field₁ b.1 b.2 = (𝒵.label X).field 0 b.1 b.2

/-- **The configurations of the Wilson part at `𝐔` are defined and are smooth moves of their
centres** (Core, `lem:wilson-configurations`), of the size `t` in the units of the layers: the four
of `HasWilsonMoves`, and `c₁`, formed at `𝐔` and at the forms `𝐇₁`, `𝐇₂`, `𝐇₃`, at the sites within
`(7/4)MR_na_n` of `X`.  At the other sites of its domain the size of `c₁` is `1/32`. -/
structure HasWilsonPartMoves (t : ℝ) (U : Config N C.size) (H₁ H₂ H₃ : Form1 N C.size) : Prop
    extends h𝒳.HasWilsonMoves hL 𝔫 R s hX 𝒵 f t U where
  /-- `c₁` is defined. -/
  body_defined : h𝒳.IsBodyConfigDefined hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃
  /-- `c₁` is a move of its centre. -/
  body : ∃ H w, (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).IsSmoothLayerMove G
    (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) 𝒵.chain.field₁.toConfig
      (ℓ.nearSize X t (1 / 32)) H w (h𝒳.bodyConfig hL 𝔫 R s X 𝒵 U f H₁ H₂ H₃)

/-- **The configurations of the Wilson part at `𝐔` are moves of those at `𝐔₀`** (Core, the
conclusion of `lem:wilson-configurations`): `c(𝐔) = (e^{ia₀A}c(𝐔₀))^w` on the domain of each
configuration `c`, with `a_i‖A(x)‖ + ‖w(x) - 1‖ ≤ t` at the sites `x` of the layer `i` of its
sequence which lie within `(7/4)MR_na_n` of `X`.  For the first four configurations the bound holds
on the whole domain; for `c₁`, formed at the forms `𝐇` and `𝐇'` at the two pairs, it is `2`
elsewhere. -/
structure AreWilsonPartMoves (t : ℝ) (U₀ U : Config N C.size)
    (H₁ H₂ H₃ H₁' H₂' H₃' : Form1 N C.size) : Prop where
  /-- The configuration `U_{n,X}(M^n(𝐔))`. -/
  free : ∃ A w, (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).IsLayerMove G univ
    (𝒵.freeConfig 𝔫 X U₀) (fun _ ↦ t) A w (𝒵.freeConfig 𝔫 X U)
  /-- The configuration `c₃^full`. -/
  full : ∃ A w, (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsLayerMove G univ
    (h𝒳.fullConfig hL 𝔫 X 𝒵 U₀) (fun _ ↦ t) A w (h𝒳.fullConfig hL 𝔫 X 𝒵 U)
  /-- The configuration `U^r_0[𝐔]`. -/
  box : ∃ A w, (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).IsLayerMove G univ
    (𝒵.boxConfig 𝔫 R s X U₀) (fun _ ↦ t) A w (𝒵.boxConfig 𝔫 R s X U)
  /-- The configuration `c^{(0)}_X[𝐔]`. -/
  label : ∃ A w, ((h𝒳 X hX).stageLocalSeq hL 𝔫 0).IsLayerMove G univ
    (h𝒳.labelConfig hL 𝔫 R s hX 𝒵 U₀ f) (fun _ ↦ t) A w (h𝒳.labelConfig hL 𝔫 R s hX 𝒵 U f)
  /-- The configuration `c₁[𝐔; f; 1]`. -/
  body : ∃ A w, (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).IsLayerMove G
    (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) (h𝒳.bodyConfig hL 𝔫 R s X 𝒵 U₀ f H₁ H₂ H₃)
      (ℓ.nearSize X t 2) A w (h𝒳.bodyConfig hL 𝔫 R s X 𝒵 U f H₁' H₂' H₃')

variable {h𝒳 hL 𝔫 R s hX 𝒵 f}

/-- **Two pairs with the same centres** (Core, `lem:wilson-configurations`): if at `𝐔₀` and at `𝐔`
the configurations are moves of the same centres, of the size `t ≤ 1/32`, then those at `𝐔` are
moves of those at `𝐔₀`, of the size `64t`. -/
theorem HasWilsonPartMoves.areWilsonPartMoves {t : ℝ} (ht : t ≤ 1 / 32) {U₀ U : Config N C.size}
    {H₁ H₂ H₃ H₁' H₂' H₃' : Form1 N C.size}
    (h₀ : h𝒳.HasWilsonPartMoves hL 𝔫 R s hX 𝒵 f t U₀ H₁ H₂ H₃)
    (h : h𝒳.HasWilsonPartMoves hL 𝔫 R s hX 𝒵 f t U H₁' H₂' H₃') :
    h𝒳.AreWilsonPartMoves hL 𝔫 R s hX 𝒵 f (64 * t) U₀ U H₁ H₂ H₃ H₁' H₂' H₃' := by
  obtain ⟨hfree, hfull, hbox, hlabel⟩ := h₀.toHasWilsonMoves.isLayerMove ht h.toHasWilsonMoves
  obtain ⟨A, w, hA⟩ := DomainSeq.exists_isLayerMove_of_smooth 𝔫.cubeTest.hG
    (fun x _ ↦ by unfold Label.nearSize; split_ifs <;> linarith) h₀.body h.body
  exact ⟨hfree, hfull, hbox, hlabel, A, w, hA.mono subset_rfl fun x _ ↦
    (Label.mul_nearSize _ _ _ x).trans_le (Label.nearSize_mono le_rfl (by norm_num) x)⟩

/-- **A centre of `c₁` exists where its data are regular** (Core, `def:chain-pair`(ii)): let `𝒵` be
centres of the body at `U`, and `Z` data of a chain over `U` with the data of the label in `X` at
`U`.  If the regular data of `c₁` for `Z` are regular with the constant `ε_⋆`, then with their
minimal configuration, continued off `𝖻_X ∩ W⁺` by the field of the centre of the label, as the
field of the chain one gets centres with that of `c₁`.  The other centres do not change. -/
theorem IsWilsonCentreAt.exists_isWilsonPartCentreAt {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {c₉ B₈ ε εs : ℝ}
    {U : GField G C.size} (h : h𝒳.IsWilsonCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε U)
    {Z : ℓ.ChainCentre G} (hbase : Z.base = U)
    (hlabel : Z.labelData X = (h𝒳 X hX).realLabelData hL 𝔫 (𝒵.label X).data (𝒵.label X).coord 0)
    (hreg : IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0))
      (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus)
        (bodyCentre 𝒳 𝔫 X { 𝒵 with chain := Z } f).data εs) :
    ∃ U₁ : GField G C.size, h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX
      { 𝒵 with chain := { Z with field₁ := U₁, radius := Kd.Cd * εs, bound := Kd.B₆ } } f K
        Kd c₉ B₈ ε εs U :=
  ⟨SupportField.extend ((𝒵.label X).field 0) (axialMinimiser 𝔫.cubeTest.hr
      (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0))
      (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) 𝔫.cubeTest.hG
      (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
      (bodyCentre 𝒳 𝔫 X { 𝒵 with chain := Z } f).data),
    { label :=
        { box_eq := h.label.box_eq
          data_eq := h.label.data_eq
          coord_eq := h.label.coord_eq
          isRegularCentre := h.label.isRegularCentre }
      full := h.full
      free := h.free
      chain_base := hbase
      chain_labelData := hlabel
      body_isRegularData := hreg
      body := ⟨rfl, SupportField.restrict_extend _ _, rfl, rfl⟩
      body_field := fun b _ hb _ _ ↦
        SupportField.extend_of_notMem _ _ fun h ↦ hb (bondsIn_mono inter_subset_right h) }⟩

end Label.AreSmallOld

section Main

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers}

/-- **The configurations of the Wilson part at a pair are moves of their centres** (Core,
`lem:wilson-configurations`, at one pair), with `c₁`: there are `δ > 0` and `ϱ`, and for `M_c ≥ ϱ`
numbers `K_⋄, C_m, C_τ ≥ 1` and `c₀ > 0`, and for every `a_⋆ ≤ c₀/2` numbers
`0 < c₁₀'' ≤ min (c₁₀, c₁₀')` and `c > 0`, with the property of `exists_hasWilsonMoves` and the
following.  Let the numbers be small (`IsWilsonPartMoveSmall`), let the centres of the body be
formed at a gauge field `U₀` whose restriction to `Y ⊇ 𝖻_X^{∼2}` is the field `U` of the base, with
regular data of `c₁` (`IsWilsonPartCentreAt`), and let `c₁` be defined at the pair and at the forms
`𝐇₁`, `𝐇₂`, `𝐇₃` (`IsWilsonPairOver`).  Then all configurations are smooth moves of their centres of
the size `C_m b₀ ≤ 1/32`, `c₁` with this size at the sites within `(7/4)MR_na_n` of `X`.

The Core states the lemma where the configurations are defined.  For the four configurations of
`HasWilsonMoves` this is a conclusion; for `c₁` it is a hypothesis, and with it the regularity of
its data at `U`. -/
theorem HasSupportMovedMinimiser.exists_hasWilsonPartMoves [ConnectedSpace G.carrier]
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) (hL28 : 28 ≤ L) :
    ∃ δ ϱ : ℝ, 0 < δ ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc →
      ∀ {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}, K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → 0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      ∃ Kc Cm Cτ c₀ : ℝ, 1 ≤ Kc ∧ 1 ≤ Cm ∧ 1 ≤ Cτ ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ →
      ∃ c₁₀'' c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesAxialOrMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}, P.aStar = a →
      ∀ {ε εs rc α τ : ℝ},
      IsWilsonPartMoveSmall C n P.toOperationParams c₁₀'' c c₀ Kc C₂₄ Cτ δ Kd.Cd ε εs rc α τ →
      ∀ {Y : Finset (Site C.size)}, ℓ.bodyDomain X 2 ⊆ Y → ∀ {U₀ : GField G C.size}
        {U : SupportField G Y}, SupportField.restrict Y U₀ = U →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG},
      h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε εs U₀ →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
        (f X).box i b ∈ G.lie ∧ ‖(f X).box i b‖ ≤ c) →
      (∀ m hm, ‖(f X).starForms ℓ X m hm‖ ≤ c) →
      Cm * labelMoveSize C P.toOperationParams Kc C₂₄ rc ≤ 1 / 32 ∧
      ∀ {q : PairOn N Y} {H₁ H₂ H₃ : Form1 N C.size},
      h𝒳.IsWilsonPairOver hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 f U (fun _ ↦ α) (fun _ ↦ τ) q
        H₁ H₂ H₃ →
      h𝒳.HasWilsonPartMoves hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) hX 𝒵 f
        (Cm * labelMoveSize C P.toOperationParams Kc C₂₄ rc) q.toConfig H₁ H₂ H₃ := by
  obtain ⟨δ, Cb, ϱ, c₁, hδ, hCb, hc₁, Hbody⟩ := hS.exists_isSmoothLayerMove_bodyConfig hK
  obtain ⟨cA, Cτ₂, hcA, -, HA⟩ :=
    Label.AreSmallOld.exists_averages_of_isLayerPairRep (N := N) hr hG L
  refine ⟨δ, ϱ, hδ, ?_⟩
  intro eMc hMc hϱ c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  obtain ⟨Kc, Cm, Cτ, c₀, hKc, hCm, hCτ, hc₀, H⟩ :=
    hS.exists_hasWilsonMoves hK hL28 hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  set Cm' := max Cm (Cb * Cm)
  have hCm' : 1 ≤ Cm' := hCm.trans (le_max_left _ _)
  have hCd : 0 ≤ Kd.Cd := zero_le_one.trans Kd.one_le_Cd
  refine ⟨Kc, Cm', max Cτ Cτ₂, min c₀ (min c₁ (1 / (32 * (Cb * Kd.Cd + 1)))), hKc, hCm',
    hCτ.trans (le_max_left _ _), by positivity, fun a ha ha₀ ↦ ?_⟩
  obtain ⟨c₁₀'', c, h₁₀, h₁₀le, h₁₀le', hc, H⟩ := H a ha (ha₀.trans (min_le_left _ _))
  refine ⟨c₁₀'', min c (min cA (1 / (32 * Cm'))), h₁₀, h₁₀le, h₁₀le', by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa ε εs rc α τ hsm Y hY U₀ U hU R f 𝒵 h𝒵 hB hA
  -- the numbers
  have hrc := hsm.rc_pos
  have hC₂₄' : 0 ≤ C₂₄ := zero_le_one.trans hC₂₄
  have hM : (1 : ℝ) ≤ (C.M : ℝ) ^ 7 := one_le_pow₀ (by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M))
  have hεc := (le_mul_of_one_le_left (hrc.trans_le hsm.rc_le).le
    (one_le_mul_of_one_le_of_one_le hC₂₄ hM)).trans hsm.box_le
  set b₀ := labelMoveSize C P.toOperationParams Kc C₂₄ rc
  have hrcb : rc ≤ b₀ := (le_mul_of_one_le_left hrc.le (by
    have : 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 := by positivity
    linarith)).trans (le_labelMoveSize hKc hC₂₄' hrc.le)
  have hb₀ : 0 ≤ b₀ := hrc.le.trans hrcb
  have hbm : b₀ ≤ Cm * b₀ := le_mul_of_one_le_left hb₀ hCm
  have hb₀c := hsm.labelMoveSize_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at hb₀c
  have hεA := hεc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hL₁ : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast C.L_pos)
  have hα := hsm.plaq_nonneg
  have hαL : α ≤ (C.L : ℝ) ^ 2 * α := le_mul_of_one_le_left hα hL₁
  have hαε := hsm.plaq_le
  have hτrc : τ ≤ rc := (le_mul_of_one_le_left hsm.form_nonneg
    (hCτ.trans (le_max_left _ Cτ₂))).trans hsm.form_le
  have hCτrc : Cτ₂ * τ ≤ rc :=
    (mul_le_mul_of_nonneg_right (le_max_right Cτ _) hsm.form_nonneg).trans hsm.form_le
  have hstar := le_min_iff.1 (hsm.star_le.trans (min_le_right _ _))
  have hfar : Cb * (Kd.Cd * εs) ≤ 1 / 32 := by
    have h₁ := hstar.2
    rw [le_div_iff₀ (by positivity)] at h₁
    linarith [hsm.star_nonneg]
  refine ⟨by linarith, fun {q H₁ H₂ H₃} ⟨⟨βd, Br, bd, A', F, hq, hbα, hbτ⟩, hdef⟩ ↦ ?_⟩
  -- the four configurations of `HasWilsonMoves`
  obtain ⟨hsize, hfour⟩ := H (hL := hL) (hX := hX) h𝔫 h𝔱 hPa
    (hsm.toIsWilsonMoveSmall.mono (min_le_left _ _) (le_max_left _ _)) hY hU
    h𝒵.toIsWilsonCentreAt
    (fun i hi b hb ↦ ⟨(hB i hi b hb).1, (hB i hi b hb).2.trans (min_le_left _ _)⟩)
    (fun m hm ↦ (hA m hm).trans (min_le_left _ _)) hq hbα hbτ
  -- the averages of the pair on the layers of the new sequence
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  obtain ⟨-, -, -, -, havg⟩ := HA rfl (𝔟 := 𝔫.toBoundaryParams) ⟨h𝔫.cubeTest_eq, hMc⟩
    h𝔫.isMinimalOrbit h𝒳 hL hX hY hU hq hα (by linarith) hsm.form_nonneg
    (hτrc.trans (hsm.rc_le.trans hεA)) hbα hbτ
  obtain ⟨H', w, h⟩ := Hbody hMc hϱ h𝔫 hX hsm.star_nonneg hstar.1
    h𝒵.body_isRegularData h𝒵.body hdef (β := Cm * b₀) (hb₀.trans hbm)
    (hsize.trans_lt (by linarith [Real.log_two_gt_d9]))
    (fun i hi ↦ by
      rw [h𝒵.chain_labelData]
      simpa only [Label.AreSmallOld.pairArguments, dite_eq_left hX] using hfour.label_data i hi)
    (fun i hi ↦ by
      rw [h𝒵.chain_base]
      exact (havg i hi).mono (inter_subset_inter_left (Scales.bondsWithin_mono
        (Label.bodyDomain_mono (Nat.zero_le 2)))) (hCτrc.trans (hrcb.trans hbm)))
    (hsm.tail_le.trans hbm)
  exact {
    toHasWilsonMoves := hfour.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hb₀)
    body_defined := hdef
    body := ⟨H', w, h.mono subset_rfl fun x _ ↦ (Label.mul_nearSize _ _ _ x).trans_le
      (Label.nearSize_mono ((mul_assoc _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hb₀)) hfar x)⟩ }

/-- **The configurations of the Wilson part at two pairs** (Core, `lem:wilson-configurations`):
there is `δ > 0`, and for `M_c` large there are numbers `K_⋄, C_m, C_τ ≥ 1` and `c₀ > 0`, and for
every `a_⋆ ≤ c₀/2` numbers `0 < c₁₀'' ≤ min (c₁₀, c₁₀')` and `c > 0`, none of which depends on the
scales, on the order `n` or on the label, with the following property.  Let `P₀ = (𝐔₀, 𝐉₀)` and
`P = (𝐔, 𝐉)` be pairs on `Y ⊇ 𝖻_X^{∼2}` with the explicit conditions of `def:evaluation-pairs` for
the new sequence, whose bases have the same gauge field `U`.  Let the numbers be small, let the
centres of the body be formed at a gauge field `U₀` whose restriction to `Y` is `U` and at the real
fields `f` of `X`, of size at most `c`, and let `c₁` be defined at both pairs.  Then each of the
configurations `U_{n,X}(M^n(𝐔))`, `c₃^full`, `U^r_0[𝐔]`, `c^{(0)}_X[𝐔]` and `c₁[𝐔; f; 1]` at `P` is
a move `(e^{ia₀A}c)^w` of its value `c` at `P₀`, with `a_i‖A(x)‖ + ‖w(x) - 1‖ ≤ C_m b₀` at the sites
`x` of the layer `i` of its sequence which lie within `(7/4)MR_na_n` of `X` and in its domain.

The module docstring compares the statement with that of the Core. -/
theorem HasSupportMovedMinimiser.exists_areWilsonPartMoves [ConnectedSpace G.carrier]
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) (hL28 : 28 ≤ L) :
    ∃ δ ϱ : ℝ, 0 < δ ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc →
      ∀ {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}, K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → 0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      ∃ Kc Cm Cτ c₀ : ℝ, 1 ≤ Kc ∧ 1 ≤ Cm ∧ 1 ≤ Cτ ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ →
      ∃ c₁₀'' c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesAxialOrMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}, P.aStar = a →
      ∀ {ε εs rc α τ : ℝ},
      IsWilsonPartMoveSmall C n P.toOperationParams c₁₀'' c c₀ Kc C₂₄ Cτ δ Kd.Cd ε εs rc α τ →
      ∀ {Y : Finset (Site C.size)}, ℓ.bodyDomain X 2 ⊆ Y → ∀ {U₀ : GField G C.size}
        {U : SupportField G Y}, SupportField.restrict Y U₀ = U →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG},
      h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε εs U₀ →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
        (f X).box i b ∈ G.lie ∧ ‖(f X).box i b‖ ≤ c) →
      (∀ m hm, ‖(f X).starForms ℓ X m hm‖ ≤ c) →
      ∀ {q₀ q : PairOn N Y} {H₁ H₂ H₃ H₁' H₂' H₃' : Form1 N C.size},
      h𝒳.IsWilsonPairOver hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 f U (fun _ ↦ α) (fun _ ↦ τ) q₀
        H₁ H₂ H₃ →
      h𝒳.IsWilsonPairOver hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 f U (fun _ ↦ α) (fun _ ↦ τ) q
        H₁' H₂' H₃' →
      h𝒳.AreWilsonPartMoves hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) hX 𝒵 f
        (Cm * labelMoveSize C P.toOperationParams Kc C₂₄ rc) q₀.toConfig q.toConfig
          H₁ H₂ H₃ H₁' H₂' H₃' := by
  obtain ⟨δ, ϱ, hδ, H⟩ := hS.exists_hasWilsonPartMoves hK hL28
  refine ⟨δ, ϱ, hδ, ?_⟩
  intro eMc hMc hϱ c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  obtain ⟨Kc, Cm, Cτ, c₀, hKc, hCm, hCτ, hc₀, H⟩ := H hMc hϱ hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  refine ⟨Kc, 64 * Cm, Cτ, c₀, hKc, by linarith, hCτ, hc₀, fun a ha ha₀ ↦ ?_⟩
  obtain ⟨c₁₀'', c, h₁₀, h₁₀le, h₁₀le', hc', H⟩ := H a ha ha₀
  refine ⟨c₁₀'', c, h₁₀, h₁₀le, h₁₀le', hc', ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa ε εs rc α τ hsm Y hY U₀ U hU R f 𝒵 h𝒵 hB hA q₀ q
    H₁ H₂ H₃ H₁' H₂' H₃' hq₀ hq
  obtain ⟨hsize, H⟩ := H h𝔫 h𝔱 hPa hsm hY hU h𝒵 hB hA
  rw [mul_assoc]
  exact (H hq₀).areWilsonPartMoves hsize (H hq)

end Main

end CoreLean.WilsonLoop
