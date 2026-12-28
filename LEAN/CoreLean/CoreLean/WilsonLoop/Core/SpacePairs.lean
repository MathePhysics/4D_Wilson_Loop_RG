module

public import CoreLean.WilsonLoop.Core.DeepMembership
public import CoreLean.WilsonLoop.Core.DeepMembershipPairs
public import CoreLean.WilsonLoop.Core.SpacingRatio
public import CoreLean.WilsonLoop.Core.ZoneRootConditions

/-!
# The pairs of the minimisers of the boxes — `lem:space-pairs`

The steps of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) read a regular term of a scale `m`
at the pair of the configuration `W^Z_m(B'')` on a domain `X̂` (`prop:near-pairs`,
`prop:near-derivatives`): a root of the first form of the sets `𝔈°_m(X̂; ρ̄)`
(`Core/EvaluationRoots.lean`), over the trivial gauge field.  The sets ask of their roots the
explicit conditions (E1)–(E4) of `def:evaluation-pairs`; `lem:space-pairs` derives them from the
membership of the pair in the space `𝔘^c_m(X̂; α₀, α₁)` of `def:pair-space` with the real part
`1`, for `α₀ ≤ ρ̄₀/(2C_J)`, `α₁ ≤ ρ̄₁/2`: on an interior domain the explicit conditions have the
one layer `X̂`, of the index `m`, with the factor `θ c_{m,m} = θ ≥ ½`.

## Main statements

* `CoreLean.WilsonLoop.IsPairSpaceRep.exists_isLayerPairRep`: a representative of `def:pair-space`
  at the scale `j` satisfies the conditions on the layers (`def:pair-space-layers`, and the
  explicit conditions of `def:evaluation-pairs`) for every bounds which dominate its constants on
  the nonempty layers, given the gauges on the cubes of the condition (ii) of the layers; with the
  real part `1` these gauges are trivial (`IsPairSpaceRep.exists_isLayerPairRep_one`).
* `CoreLean.WilsonLoop.mem_scaledEvaluationPairs_of_isPairSpaceRep`: **`lem:space-pairs`**, a root
  of the minimisers over the trivial gauge field which is a representative of `𝔘^c_m(X̂; α₀, α₁)`
  with the real part `1` is a pair of `𝔈°_m(X̂; θρ̄)`.
* `CoreLean.WilsonLoop.ofCurrent_zoneE_mem_scaledEvaluationPairs`: so for the roots of the first
  form, the pairs of upstream's charts (`ZoneChart`), with the roots `EvaluationRoots.ofZone`.
* `CoreLean.WilsonLoop.Label.antitone_Ω`, `CoreLean.WilsonLoop.DomainSeq.antitone_Ω`: the domains
  of a label decrease, the hypothesis `Antitone Ω` of the statements on interior domains.

## Implementation notes

* **The radii at the scale `m`.**  The Core's radii `ρ̄` are constant
  (`EvaluationRadii.IsConstant`); on an interior domain only the radii of the scale `m` are read,
  and the statement asks `α₀ ≤ ρ_{0,m}/(2C_J)`, `α₁ ≤ ρ_{1,m}/2`, which is the Core's hypothesis
  for constant radii.
* **The label decreases** (`Antitone Ω`, the Core's `Ω₁ ⊃ ⋯ ⊃ Ω_j`): then an interior domain has
  no layer below its scale (`IsInteriorDomain.layerOf_eq_empty`).
* **The second part of the lemma** (the pairs of `W^Z_m(B'')` near `X̂` on the polydisc of
  `prop:near-derivatives`(iv), with `eq:space-pairs-weighted`) is in
  `Core/SpacePairsNear.lean`.

## References

* Core `lem:space-pairs`, `def:pair-space`, `def:pair-space-layers`, `def:evaluation-pairs`,
  the sets `𝔈°` before `prop:deep-membership`, `eq:layer-factor`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WilsonLoop

open LatticePaths

/-! ### The labels decrease -/

/-- **The domains of a sequence decrease** (Core `def:sequence`): `Ω_j ⊆ Ω_i` for `i ≤ j`. -/
theorem DomainSeq.antitone_Ω {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    (D : DomainSeq S e he R) : Antitone D.Ω := fun _ _ h ↦ D.Ω_anti h

/-- **The domains of a label decrease** (Core `def:label`: `Ω₁ ⊃ ⋯ ⊃ Ω_j`), the hypothesis
`Antitone Ω` of the statements on interior domains (`IsInteriorDomain.layerOf_eq_empty`). -/
theorem Label.antitone_Ω {C : CubeSystem} {ord : ℕ} (ℓ : Label C ord) : Antitone ℓ.Ω :=
  ℓ.toDomainSeq.antitone_Ω

/-! ### From the space of one scale to the conditions on the layers -/

section Layers

variable {C : CubeSystem} {G : GaugeGroup N} {βd Br : ℝ} {Ω : ℕ → Finset (Site C.size)} {j : ℕ}
  {X : Finset (Site C.size)} {α₀ α₁ γ₀ : ℝ} {q : PairOn N X} {U : SupportField G X}
  {A' : Form1 N C.size} {bd : LayerBounds}

/-- A bound `v ≤ α (a₀/a_j)²` with `v ≥ 0` gives `v ≤ b (a₀/a_i)²` at the scale `i ≤ j`, for
`α ≤ b`: the units `(a₀/a_i)²` are the larger ones, and `α ≥ 0`. -/
private theorem le_mul_spacing_sq_of_le {v α b : ℝ} {i : ℕ} (hv : 0 ≤ v)
    (h : v ≤ α * (C.spacing 0 / C.spacing j) ^ 2) (hij : i ≤ j) (hα : α ≤ b) :
    v ≤ b * (C.spacing 0 / C.spacing i) ^ 2 := by
  have h0 := C.spacing_pos 0
  have hj := C.spacing_pos j
  have hα₀ : 0 ≤ α := nonneg_of_mul_nonneg_left (hv.trans h) (by positivity)
  calc v ≤ α * (C.spacing 0 / C.spacing j) ^ 2 := h
    _ ≤ α * (C.spacing 0 / C.spacing i) ^ 2 :=
      mul_le_mul_of_nonneg_left (C.antitone_spacing_div_sq hij) hα₀
    _ ≤ b * (C.spacing 0 / C.spacing i) ^ 2 := mul_le_mul_of_nonneg_right hα (sq_nonneg _)

/-- **A representative of the space of one scale satisfies the conditions on the layers** (Core,
between `def:pair-space` and `def:pair-space-layers`, not stated in the Core; the first step of the
proof of
`lem:space-pairs`): a representative of `𝔘^c_j(X; α₀, α₁)` with the size `γ₀` of the second entry,
the real part `U` and the form `A'` satisfies the conditions on the layers of the label `Ω` at the
scale `j` (`IsLayerPairRep`) with the forms of its second entry, for every bounds `bd` which on the
nonempty layers `X_i`, `i ≤ j`, dominate its constants (`α₀ ≤ bd.plaq i`, `γ₀ ≤ bd.size i`,
`α₁ ≤ bd.form i`), given the gauges of `def:pair-space-layers`(ii) on the cubes, for an exponent
`β_d ≥ 0`.  On a layer `X_i` the units `a_i ≤ a_j` are the smaller ones: the bounds of the scale
`j` hold at the scale `i`.  The converse on the top domain is
`IsLayerPairRep.isPairSpaceRep_of_subset`. -/
theorem IsPairSpaceRep.exists_isLayerPairRep (h : IsPairSpaceRep C G βd Br j α₀ α₁ γ₀ q U A')
    (hβd : 0 ≤ βd)
    (hb : ∀ i ≤ j, (layerOf Ω j X i).Nonempty →
      α₀ ≤ bd.plaq i ∧ γ₀ ≤ bd.size i ∧ α₁ ≤ bd.form i)
    (hclass : ∀ i < j, ∀ B : CoverBox, B.IsClassCube (C.L ^ (C.eM + i)) Ω i →
      HasGaugeOn G (C.spacing 0) (U.extend 1).toConfig {z | z ∈ B.sites ∧ ofs 0 z ∈ X}
        (C.spacing i) (B.side * C.spacing 0 / C.spacing i * Br * bd.box i))
    (htop : ∀ B : CoverBox, B.IsSizedCube (C.L ^ (C.eM + j)) → (∀ z ∈ B.sites, ofs 0 z ∈ Ω j) →
      HasGaugeOn G (C.spacing 0) (U.extend 1).toConfig {z | z ∈ B.sites ∧ ofs 0 z ∈ X}
        (C.spacing j) (B.side * C.spacing 0 / C.spacing j * Br * bd.box j)) :
    ∃ F, IsLayerPairRep C G βd Br Ω j bd q U A' F := by
  obtain ⟨F, hF, hsize⟩ := h.size
  have hsp : ∀ i ≤ j, C.spacing i ≤ C.spacing j := fun i hi ↦ C.spacing_monotone hi
  refine ⟨F,
    { eq := h.eq
      forms := hF
      J_mem := h.J_mem
      plaq_le := fun i hi x μ ν hμν hp hx ↦ le_mul_spacing_sq_of_le (NNReal.coe_nonneg _)
        (h.plaq_le x μ ν hμν hp) hi (hb i hi ⟨x, hx⟩).1
      plaq_pair_le := fun i hi x μ ν hμν hp hx ↦ le_mul_spacing_sq_of_le (hs_nonneg _)
        (h.plaq_pair_le x μ ν hμν hp) hi (hb i hi ⟨x, hx⟩).1
      size := fun i hi ↦ ?_
      box_class := hclass
      box_top := htop
      form_mem := h.form_mem
      form_le := fun i hi b hbX hx ↦ ?_
      grad_le := fun i hi x hx μ ν hp ↦ ?_ }⟩
  · rcases (layerOf Ω j X i).eq_empty_or_nonempty with he | hne
    · rw [he]
      exact F.isOfSizeOn_empty _ X i βd _
    obtain ⟨x, hx⟩ := hne
    have hxX := layerOf_subset Ω j X i hx
    have hγ : 0 ≤ γ₀ := (by positivity : (0 : ℝ) ≤ C.spacing j ^ 2 * ‖F.ψ x‖).trans
      (hsize.ψ_le x hxX hxX)
    refine ((hsize.of_scale_le hi hγ hβd).mono subset_rfl (layerOf_subset Ω j X i)).mono_const ?_
    have hr0 : 0 ≤ C.spacing i / C.spacing j := div_nonneg (C.spacing_pos i).le (C.spacing_pos j).le
    have hr1 : C.spacing i / C.spacing j ≤ 1 := (div_le_one (C.spacing_pos j)).2 (hsp i hi)
    exact (mul_le_of_le_one_left hγ (pow_le_one₀ hr0 hr1)).trans (hb i hi ⟨x, hx⟩).2.1
  · calc C.spacing i * ‖A' b.1 b.2‖ ≤ C.spacing j * ‖A' b.1 b.2‖ :=
          mul_le_mul_of_nonneg_right (hsp i hi) (norm_nonneg _)
      _ ≤ α₁ := h.form_le b hbX
      _ ≤ bd.form i := (hb i hi ⟨_, hx⟩).2.2
  · calc C.spacing i ^ 2 * ‖Dfw (C.spacing 0 : ℂ) (U.extend 1).toConfig μ (A' ν) x‖
        ≤ C.spacing j ^ 2 * ‖Dfw (C.spacing 0 : ℂ) (U.extend 1).toConfig μ (A' ν) x‖ :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (C.spacing_pos i).le (hsp i hi) 2) (norm_nonneg _)
      _ ≤ α₁ := h.grad_le x μ ν hp
      _ ≤ bd.form i := (hb i hi ⟨x, hx⟩).2.2

/-- **A representative with the real part `1` satisfies the conditions on the layers** (Core, the
proof of `lem:space-pairs`: "the condition (E2) holds for `U = id` with the gauge transformation
`id` and the form `A = 0`"): the gauges on the cubes are trivial, for bounds of the gauges
`bd.box i ≥ 0` and `B_r ≥ 0` (`IsPairSpaceRep.exists_isLayerPairRep`). -/
theorem IsPairSpaceRep.exists_isLayerPairRep_one (h : IsPairSpaceRep C G βd Br j α₀ α₁ γ₀ q 1 A')
    (hβd : 0 ≤ βd) (hBr : 0 ≤ Br) (hbox : ∀ i ≤ j, 0 ≤ bd.box i)
    (hb : ∀ i ≤ j, (layerOf Ω j X i).Nonempty →
      α₀ ≤ bd.plaq i ∧ γ₀ ≤ bd.size i ∧ α₁ ≤ bd.form i) :
    ∃ F, IsLayerPairRep C G βd Br Ω j bd q 1 A' F := by
  have hc := SupportField.toConfig_extend_one_one (G := G) (D := X)
  refine h.exists_isLayerPairRep hβd hb (fun i hi B _ ↦ ?_) (fun B _ _ ↦ ?_)
  · rw [hc]
    exact HasGaugeOn.one (mul_nonneg (boxFactor_nonneg C B i hBr) (hbox i hi.le))
  · rw [hc]
    exact HasGaugeOn.one (mul_nonneg (boxFactor_nonneg C B j hBr) (hbox j le_rfl))

end Layers

/-! ### `lem:space-pairs` -/

section SpacePairs

variable [NeZero N] {C : CubeSystem} {G : GaugeGroup N} {P : PairSpaceParams N C G}
  {Ω : ℕ → Finset (Site C.size)} {D : ℕ → Set (Finset (Site C.size))} {R : EvaluationRadii}
  {m : ℕ} {X : Finset (Site C.size)} {α₀ α₁ : ℝ}

/-- **The explicit conditions with the radii `θρ` on an interior domain** (Core, the proof of
`lem:space-pairs`): a representative of `𝔘^c_m(X; α₀, α₁)` with the real part `1` and the size
`α₀` of the second entry satisfies the explicit conditions with the radii `θρ` at the scale `m` on
a domain `X` which is interior at the scale `m` for a decreasing label, for
`α₀ ≤ ρ_{0,m}/(2C_J)` and `α₁ ≤ ρ_{1,m}/2`.  The only layer is `X`, of the index `m`, with the
factor `θ c_{m,m} = θ ≥ ½`: the plaquettes are at most `α₀ ≤ θρ_{0,m}` (E1), the second entry of
the size `α₀ ≤ θρ_{0,m}/C_J` (E4), the form at most `α₁ ≤ θρ_{1,m}` (E3), and the gauges of (E2)
are trivial. -/
theorem IsPairSpaceRep.hasExplicitConditions_scaledBounds {q : PairOn N X} {A' : Form1 N C.size}
    (hΩ : Antitone Ω) (hX : IsInteriorDomain C Ω m X) (hα₀ : α₀ ≤ R.ρ₀ m / (2 * R.CJ))
    (hα₁ : α₁ ≤ R.ρ₁ m / 2) (h : IsPairSpaceRep C G P.βd P.Br m α₀ α₁ α₀ q 1 A') :
    HasExplicitConditions P Ω (R.scaledBounds P.β m) m q 1 := by
  have hCJ := R.one_le_CJ
  have hθ := R.half_le_θ
  have hρ₀ := R.ρ₀_pos m
  have hρ₁ := R.ρ₁_pos m
  have hle₀ : R.ρ₀ m / (2 * R.CJ) ≤ R.θ * R.ρ₀ m / R.CJ := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hθ (mul_pos hρ₀ (zero_lt_one.trans_le hCJ)).le]
  have hle₀' : R.θ * R.ρ₀ m / R.CJ ≤ R.θ * R.ρ₀ m :=
    div_le_self (mul_pos R.θ_pos hρ₀).le hCJ
  have hb : ∀ i ≤ m, (layerOf Ω m X i).Nonempty → α₀ ≤ (R.scaledBounds P.β m).plaq i ∧
      α₀ ≤ (R.scaledBounds P.β m).size i ∧ α₁ ≤ (R.scaledBounds P.β m).form i := by
    intro i hi hne
    obtain rfl : i = m := by
      by_contra hne'
      exact hne.ne_empty (hX.layerOf_eq_empty hΩ (lt_of_le_of_ne hi hne'))
    simp only [EvaluationRadii.scaledBounds, EvaluationRadii.scaledBy, LayerBounds.explicit,
      layerFactor_self, mul_one]
    refine ⟨hα₀.trans (hle₀.trans hle₀'), hα₀.trans hle₀, hα₁.trans ?_⟩
    nlinarith
  obtain ⟨F, hF⟩ := h.exists_isLayerPairRep_one P.βd_pos.le P.Br_nonneg
    (fun i hi ↦ (EvaluationRadii.nonnegUpTo_scaledBounds P.β_lt_one.le i hi).2.2.1) hb
  exact ⟨A', F, hF⟩

/-- **`lem:space-pairs`: the pairs of the minimisers of the boxes.**  Let `X` be an admissible
domain which is interior at the scale `m ≤ k` for a decreasing label `Ω`, and let `q` be a root of
the minimisers at the scale `m` on `X` over the trivial gauge field (`(q, 1) ∈ ρ.minimiser m X`,
the Core's kind (i) over the trivial gauge field) which is a representative of
`𝔘^c_m(X; α₀, α₁)` with the real part `1` (with `γ₀ = α₀`), for `α₀ ≤ ρ_{0,m}/(2C_J)` and
`α₁ ≤ ρ_{1,m}/2`.  Then `q` is a pair of `𝔈°_m(X; θρ̄)`, with the gauge field `1`.

The Core states it for constant radii `ρ̄`, with `α₀ ≤ ρ̄₀/(2C_J)`, `α₁ ≤ ρ̄₁/2`; only the radii of
the scale `m` are read.  Its second part, for the pairs of `W^Z_m(B'')` on the polydisc of
`prop:near-derivatives`(iv), is `ofCurrent_zoneE_mem_scaledEvaluationPairs_of_near`. -/
theorem mem_scaledEvaluationPairs_of_isPairSpaceRep {ρ : EvaluationRoots C G} {q : PairOn N X}
    {A' : Form1 N C.size} (hΩ : Antitone Ω) (hXD : X ∈ D m) (hX : IsInteriorDomain C Ω m X)
    (hm : m ≤ C.k) (hr : (q, 1) ∈ ρ.minimiser m X) (hα₀ : α₀ ≤ R.ρ₀ m / (2 * R.CJ))
    (hα₁ : α₁ ≤ R.ρ₁ m / 2) (h : IsPairSpaceRep C G P.βd P.Br m α₀ α₁ α₀ q 1 A') :
    q ∈ scaledEvaluationPairs P Ω D R ρ m X := by
  have hF := h.hasExplicitConditions_scaledBounds hΩ hX hα₀ hα₁
  exact ⟨1, .minimiser hXD hX hm hr hF.plusBounds_of_scaledBounds, hF⟩

open Lattices RetainedSmallField RetainedVariational SequenceIndex in
/-- **`lem:space-pairs` for the roots of the first form** (Core, the sets `𝔈°` before
`prop:deep-membership`): the pair `(e^{ia₀ℋ(B)}, J(e^{ia₀ℋ(B)}))` of a chart of upstream's
(`ZoneChart`) of a minimal sequence of a set `Z ⊇ X`, with data `B` with values in `𝔤^c` in the
polydisc of the chart, whose layers have an index of at least `m` and whose weighted supremum is at
most `ϱ⋆` at the points whose blocks contain a site of `X`, is a pair of `𝔈°_m(X; θρ̄)` formed with
the roots `EvaluationRoots.ofZone`, if it is a representative of `𝔘^c_m(X; α₀, α₁)` with the real
part `1`, `α₀ ≤ ρ_{0,m}/(2C_J)`, `α₁ ≤ ρ_{1,m}/2`, on an admissible domain `X` interior at the
scale `m ≤ k` for a decreasing label.  Unlike `isEvaluationPair_ofZone_zoneE`, the data need not be
small away from `X`. -/
theorem ofCurrent_zoneE_mem_scaledEvaluationPairs {Klr : ℝ} {hKlr : 0 < Klr} {ρ₁ : ℝ}
    {base : (m : ℕ) → (X : Finset (Site C.size)) → Set (PairOn N X × SupportField G X)}
    {base_restrict : IsRestrictClosed base}
    {chain : (m' : ℕ) → (Y : Finset (Site C.size)) → Set (PairOn N Y × SupportField G Y)}
    {Z : Set (Tor (ellT C.seqDom.L C.seqDom.mT))} {l : ℕ} {hl : l ≤ C.seqDom.k}
    {A' : Form1 N C.size} (hΩ : Antitone Ω) (hXD : X ∈ D m) (hX : IsInteriorDomain C Ω m X)
    (hm : m ≤ C.k) (c : ZoneChart C.seqDom P.setting.pair Z l hl)
    {B : LBond (zoneT C.seqDom P.setting.pair Z l hl) → Mat} (hZ : C.toTorus X ⊆ Z)
    (hB : ∀ b, B b ∈ G.lieC) (hBn : ‖B‖ < P.setting.consts.C_d * cubeEps C.seqDom P.setting.pair)
    (hdet : ∀ q ∈ (zoneT C.seqDom P.setting.pair Z l hl).detSet,
      (∃ x ∈ X, C.emb x ∈ (zoneT C.seqDom P.setting.pair Z l hl).Δy q) →
        m ≤ q.1 ∧ weightedSup _ P.setting.consts.δ B q.2 ≤ starRadius Klr ρ₁)
    (hα₀ : α₀ ≤ R.ρ₀ m / (2 * R.CJ)) (hα₁ : α₁ ≤ R.ρ₁ m / 2)
    (h : IsPairSpaceRep C G P.βd P.Br m α₀ α₁ α₀
      (PairOn.ofCurrent (C.spacing 0) P.setting.hG X ((zoneE c B).cast C.size_eq_N0.symm)) 1 A') :
    PairOn.ofCurrent (C.spacing 0) P.setting.hG X ((zoneE c B).cast C.size_eq_N0.symm) ∈
      scaledEvaluationPairs P Ω D R (EvaluationRoots.ofZone P Klr hKlr ρ₁ base base_restrict chain)
        m X :=
  mem_scaledEvaluationPairs_of_isPairSpaceRep hΩ hXD hX hm
    (zoneRoots_subset_ofZone m X ⟨Z, l, hl, c, B, hZ, hB, hBn, hdet, rfl⟩) hα₀ hα₁ h

end SpacePairs

end WilsonLoop

end CoreLean
