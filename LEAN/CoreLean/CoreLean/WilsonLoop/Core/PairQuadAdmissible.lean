module

public import CoreLean.SA2l
public import CoreLean.WilsonLoop.Core.DomainTerms
public import CoreLean.WilsonLoop.Core.MinimalSequenceBridge
public import CoreLean.WilsonLoop.Core.MovedPairForms
public import CoreLean.WilsonLoop.Core.PairBoxHull
public import CoreLean.WilsonLoop.Core.PairQuad
public import CoreLean.WilsonLoop.Core.StepWalksExistence

/-!
# The admissibility of the quadruple of a pair — `lem:space-admissible`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:space-admissible`) shows that the
quadruple `q₁ = (𝐔, K, ψ, p'')` of a pair `(𝐔, 𝐉)` of the space of pairs on a union `Z` of cubes
of `π_{n+1}` (`pairQuad`), and the quadruples `q_t` formed with `X ↦ X_R + itX_I`
(`pairQuadMix`), are admissible on `Z⁻` for the local domains `𝔔_{ΓX}` of the walks of the step;
`q₁` is also admissible for `𝔔_X`.  Upstream has proved the lemma on its own objects
(`WalkFamilies.space_admissible_T`, on upstream's pairs on a set of the torus).  This file states
it for our pairs and connects the two.

## Main definitions

* `CoreLean.WilsonLoop.IsPairSpaceFormsRep`: a representative `(U, A')` of a pair with the
  conditions (i)–(iii) of `def:pair-space`, and forms `K`, `ψ`, `p` of its second entry, with `K` a
  `2`-form.
* `CoreLean.WilsonLoop.SecondEntryForms.offDiag`: the forms with the diagonal `K_{μμ}` set to `0`.
* `CoreLean.WilsonLoop.SecondEntryForms.restrictK`: the forms with `K` continued by `0` off the
  plaquettes of a set.
* `CoreLean.WilsonLoop.pairQuadMix`: the quadruple `q_t` of `lem:space-admissible`.
* `CoreLean.WilsonLoop.SpaceAdmissibleSetting`: the setting of `lem:space-admissible`.

## Main statements

* `CoreLean.WilsonLoop.IsPairSpaceRep.exists_isPairSpaceFormsRep`: every representative of
  `def:pair-space` has forms of its second entry with `K` a `2`-form.
* `CoreLean.WilsonLoop.IsPairSpaceConfigRep.U_mem_complexified` supplies the configuration
  hypothesis of `isCore_pairQuad`.
* `CoreLean.WilsonLoop.IsPairSpaceConfigRep.pairQuadMix_one`: `q_1 = q₁`.
* `CoreLean.WilsonLoop.pairQuad_eq_upstream`: `q₁` is upstream's quadruple `(𝐔, K, ψ, p'')`.
* The hypotheses of upstream's statement for our pairs: `DomainSeq.innerSites_cast_subset_interior`
  (`Z⁻`), `IsPairSpaceConfigRep.boxGaugeG` (the gauges of (i)),
  `SecondEntryForms.IsFormOf.divergenceFormsOn` (the forms of (iii), with the Hölder numbers
  `holder2On_cast_le` and `holder0On_cast_le`; `holderGradOn_cast_le` for the gradient of a
  `1`-form); the others are in
  `Core/PairSpaceUpstreamBridge.lean`, `Core/MinimalSequenceBridge.lean` and
  `Core/PairBoxHull.lean`.
* `CoreLean.WilsonLoop.IsWalkStep.toSpaceAdmissibleSetting`: a step of the walks as in the Core
  is in the setting of `lem:space-admissible`.
* `CoreLean.WilsonLoop.admissible_pairQuad`: **`lem:space-admissible`**, from upstream's
  `space_admissible_T`.
  `admissible_qXT_pairQuad` and `admissible_pairQuadMix` are its parts for `𝔔_X` and for `q_t`.

## Implementation notes

* **`K` is a `2`-form.**  `IsFormOf` asks the antisymmetry `K_{νμ} = -K_{μν}` on the plaquettes of
  `Z` only; `lem:space-admissible` reads `K` as a `2`-form (`def:local-divergence-form`), and
  upstream asks it everywhere.  `IsPairSpaceFormsRep` asks it everywhere; every representative has
  such forms (`IsPairSpaceRep.exists_isPairSpaceFormsRep`).
* **The exponents.**  `β` is the exponent of the local domains `𝔔^γ_v`, `β_d ≥ β` that of the
  pair space, as upstream's statement.
* The quadruples are on the lattice `T^{(0)}` of upstream's sequence `D.toSeqDom`, of the size of
  the cube system; the set `Z⁻` is `CubeGrid.innerSites` of the transported grid.
* Several lemmas here belong in `Core/DivergenceForm.lean` or `Core/Locality.lean`
  (`SecondEntryForms.Ds2_congr_K`, `IsFormOf.congr_K`, `HolderBoundOn.congr_fun`); they are here
  because those modules have 85 downstream modules.  The bridge lemmas which use upstream's
  `BoxGaugeG` (`CoreLean/SA0.lean`) or the transport of forms (`Core/PairQuad.lean`) are here
  rather than in `Core/PairSpaceUpstreamBridge.lean`, which imports neither.

## References

* Core `lem:space-admissible`, `def:pair-space`, `def:local-divergence-form`,
  `def:localisation`, `lem:unit-second-entry`, `lem:vertex-walks`, `def:unit-walks`.
-/

@[expose] public section

open Finset Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal RetainedUnit
  WalkFamilies LatticePaths SupportCont SequenceOperators RetainedGauge RetainedVariational
  RetainedSmallField

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

/-- The configuration of a representative in `def:pair-space` takes values in `G^c` on the
bonds of `X`. This gives the configuration hypothesis of `determinantPolymerTerm_pairQuad_eq`
in `lem:pair-terms`(ii). -/
theorem IsPairSpaceConfigRep.U_mem_complexified {G : GaugeGroup N}
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] {C : CubeSystem} {Br : ℝ} {j : ℕ}
    {X : Finset (Site C.size)} {α₀ α₁ : ℝ} {q : PairOn N X} {U : SupportField G X}
    {A' : Form1 N C.size} (hq : IsPairSpaceConfigRep C G Br j α₀ α₁ q U A') (hG : G.LieInput)
    (b : ↥(bondsIn X)) : q.U b ∈ G.complexified := by
  rw [← PairOn.toConfig_of_mem q b.2]
  exact hq.toConfig_mem_complexified hG G.carrier_le_complexified _ _

/-! ### Representatives with the forms of their second entry -/

/-- **A representative of a pair with the forms of its second entry** (Core, `def:pair-space`,
`def:local-divergence-form`, `lem:space-admissible`): the real part `U` and the `1`-form `A'` with
the conditions (i)–(iii) of `def:pair-space` on the configuration (`IsPairSpaceConfigRep`), the
second entry with values in `𝔤^c`, and forms `K`, `ψ`, `p` of the second entry with respect to `U`
of the size `γ₀` at the scale `j` with the Hölder exponent `β_d`, with `K` a `2`-form. -/
structure IsPairSpaceFormsRep (C : CubeSystem) (G : GaugeGroup N) (βd Br : ℝ) (j : ℕ)
    {X : Finset (Site C.size)} (α₀ α₁ γ₀ : ℝ) (q : PairOn N X) (U : SupportField G X)
    (A' : Form1 N C.size) (F : SecondEntryForms N C.size) : Prop
    extends IsPairSpaceConfigRep C G Br j α₀ α₁ q U A' where
  /-- The second entry has its values in `𝔤^c` at every bond of `X`. -/
  J_mem : ∀ b, q.J b ∈ G.lieC
  /-- `𝐉 = D^*_U K + D_U ψ + p` at the interior bonds of `X` (`eq:divergence-form`). -/
  isFormOf : F.IsFormOf G (C.spacing 0) (U.extend 1).toConfig X q.J
  /-- The forms are of the size `γ₀` at the scale `j` (`eq:local-divergence-size`). -/
  isOfSizeOn : F.IsOfSizeOn (U.extend 1).toConfig X X j βd γ₀
  /-- `K` is a `2`-form. -/
  K_antisymm : ∀ μ ν x, F.K ν μ x = -F.K μ ν x

/-- A representative with forms is a representative of `def:pair-space`. -/
theorem IsPairSpaceFormsRep.isPairSpaceRep {C : CubeSystem} {G : GaugeGroup N} {βd Br : ℝ}
    {j : ℕ} {X : Finset (Site C.size)} {α₀ α₁ γ₀ : ℝ} {q : PairOn N X} {U : SupportField G X}
    {A' : Form1 N C.size} {F : SecondEntryForms N C.size}
    (h : IsPairSpaceFormsRep C G βd Br j α₀ α₁ γ₀ q U A' F) :
    IsPairSpaceRep C G βd Br j α₀ α₁ γ₀ q U A' :=
  { h.toIsPairSpaceConfigRep with J_mem := h.J_mem, size := ⟨F, h.isFormOf, h.isOfSizeOn⟩ }

/-! ### Forms with `K` a `2`-form -/

namespace SecondEntryForms

variable {n : ℕ} [NeZero n] {G : GaugeGroup N} {a : ℂ} {U : Config N n} {X : Finset (Site n)}
  {J : WilsonLoop.bondsIn X → Matrix (Fin N) (Fin N) ℂ} {F : SecondEntryForms N n}
  {K' : Form2 N n}

/-- **`D^*_U K` at an interior bond of `X` reads `K` on the plaquettes of `X` only**: the values
`K_{νμ}(x)` and `K_{νμ}(x - e_ν)`.

This belongs in `Core/Locality.lean`, next to `Ds2_congr`. -/
theorem Ds2_congr_K (a : ℂ) (U : Config N n) {K K' : Form2 N n}
    (hK : ∀ x μ ν, plaqCorners x μ ν ⊆ X → K' μ ν x = K μ ν x) {b : Fin 4 × Site n}
    (hb : b ∈ innerBondsIn X) : Ds2 a U K' b.1 b.2 = Ds2 a U K b.1 b.2 := by
  simp only [Ds2]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs with hν
  · obtain ⟨h₁, h₂⟩ := mem_innerBondsIn.1 hb ν hν
    simp only [Dbw]
    rw [hK _ _ _ h₁, hK _ _ _ h₂]
  · rfl

/-- **Forms of a second entry read `K` on the plaquettes of `X` only**: `K` may be replaced by a
`2`-form `K'` equal to it on the plaquettes of `X`. -/
theorem IsFormOf.congr_K (hF : F.IsFormOf G a U X J)
    (hK : ∀ x μ ν, plaqCorners x μ ν ⊆ X → K' μ ν x = F.K μ ν x) :
    (⟨K', F.ψ, F.p⟩ : SecondEntryForms N n).IsFormOf G a U X J where
  K_mem x μ ν hx := by
    change K' μ ν x ∈ G.lieC
    rw [hK x μ ν hx]
    exact hF.K_mem x μ ν hx
  K_antisymm x μ ν hx := by
    change K' ν μ x = -K' μ ν x
    rw [hK x ν μ (plaqCorners_comm x μ ν ▸ hx), hK x μ ν hx, hF.K_antisymm x μ ν hx]
  ψ_mem := hF.ψ_mem
  p_mem := hF.p_mem
  eq b hb := by
    rw [hF.eq b hb]
    change _ = Ds2 a U K' b.1 b.2 + _ + _
    rw [Ds2_congr_K a U hK hb]

end SecondEntryForms

/-- **The Hölder bound reads the function on its cells in `X` only**: it holds for `g` if it holds
for `f` and `g = f` at the sites whose cell lies in `X`.

This belongs in `Core/DivergenceForm.lean`, next to `HolderBoundOn.congr`. -/
theorem HolderBoundOn.congr_fun {n : ℕ} [NeZero n] {U : Config N n} {X T : Finset (Site n)}
    {s : ℕ} {ι : Type*} {cell : ι → Set (Fin 4 → ℤ)} {f g : ι → Form0 N n} {c β : ℝ}
    (h : HolderBoundOn U X T s cell f c β)
    (hfg : ∀ i x, (∀ z ∈ cell i, ofs x z ∈ X) → g i x = f i x) :
    HolderBoundOn U X T s cell g c β := by
  intro i x x' γ hx hx' hγ h0 hs hX
  have h₁ : g i x = f i x := hfg i x fun z hz ↦ hX z (subset_boxHull _ (Or.inl hz))
  have h₂ : g i x' = f i x' := hfg i x' fun z hz ↦ by
    have := hX _ (subset_boxHull _ (Or.inr (Set.vadd_mem_vadd_set hz)))
    rwa [vadd_eq_add, ← ofs_ofs, ofs_displacement] at this
  rw [h₁, h₂]
  exact h i x x' γ hx hx' hγ h0 hs hX

/-- The corners of `p_{μν}(x)` are the sites of the cell `plaqCell μ ν` at `x`. -/
theorem plaqCorners_subset_of_forall_plaqCell {n : ℕ} [NeZero n] {x : Site n} {μ ν : Fin 4}
    {X : Finset (Site n)} (h : ∀ z ∈ plaqCell μ ν, ofs x z ∈ X) : plaqCorners x μ ν ⊆ X := by
  have e₁ (ρ : Fin 4) : ofs x (Pi.single ρ 1) = x + unit n ρ := by
    simpa [ofs_zero] using ofs_add_single x 0 ρ 1
  have e₂ : ofs x (Pi.single μ 1 + Pi.single ν 1) = x + unit n μ + unit n ν := by
    rw [ofs_add_single, e₁]
    simp
  rw [plaqCorners_subset_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [ofs_zero] using h 0 (zero_mem_plaqCell μ ν)
  · rw [← e₁]
    exact h _ (by simp [plaqCell])
  · rw [← e₁]
    exact h _ (by simp [plaqCell])
  · rw [← e₂]
    exact h _ (by simp [plaqCell])

namespace SecondEntryForms

/-- **The size of forms reads `K` on the plaquettes of `X` only**: `K` may be replaced by a
`2`-form `K'` equal to it on the plaquettes of `X`. -/
theorem IsOfSizeOn.congr_K {S : Scales} {F : SecondEntryForms N S.size} {U : Config N S.size}
    {X T : Finset (Site S.size)} {j : ℕ} {β γ : ℝ} {K' : Form2 N S.size}
    (h : F.IsOfSizeOn U X T j β γ)
    (hK : ∀ x μ ν, plaqCorners x μ ν ⊆ X → K' μ ν x = F.K μ ν x) :
    (⟨K', F.ψ, F.p⟩ : SecondEntryForms N S.size).IsOfSizeOn U X T j β γ where
  K_le x hx μ ν hp := by
    change _ * ‖K' μ ν x‖ ≤ γ
    rw [hK x μ ν hp]
    exact h.K_le x hx μ ν hp
  K_holder := h.K_holder.congr_fun fun i x hx ↦
    hK x i.1 i.2 (plaqCorners_subset_of_forall_plaqCell hx)
  ψ_le := h.ψ_le
  ψ_holder := h.ψ_holder
  p_le := h.p_le

variable {n : ℕ} [NeZero n] {G : GaugeGroup N} {a : ℂ} {U : Config N n} {X : Finset (Site n)}
  {J : WilsonLoop.bondsIn X → Matrix (Fin N) (Fin N) ℂ} {F : SecondEntryForms N n}

/-- **`K` continued by `0` off the plaquettes of `X`**: the forms with `K_{μν}(x)` replaced by `0`
where the corners of `p_{μν}(x)` do not all lie in `X`. -/
def restrictK (F : SecondEntryForms N n) (X : Finset (Site n)) : SecondEntryForms N n :=
  ⟨fun μ ν x ↦ if plaqCorners x μ ν ⊆ X then F.K μ ν x else 0, F.ψ, F.p⟩

omit [NeZero n] in
theorem restrictK_K_of_subset {μ ν : Fin 4} {x : Site n} (hx : plaqCorners x μ ν ⊆ X) :
    (F.restrictK X).K μ ν x = F.K μ ν x :=
  ite_eq_left hx

/-- The forms with `K` continued by `0` are forms of the same second entry. -/
theorem IsFormOf.restrictK (hF : F.IsFormOf G a U X J) : (F.restrictK X).IsFormOf G a U X J :=
  hF.congr_K fun _ _ _ h ↦ ite_eq_left h

/-- The forms with `K` continued by `0` have the same size. -/
theorem IsOfSizeOn.restrictK {S : Scales} {F : SecondEntryForms N S.size} {U : Config N S.size}
    {X T : Finset (Site S.size)} {j : ℕ} {β γ : ℝ} (h : F.IsOfSizeOn U X T j β γ) :
    (F.restrictK X).IsOfSizeOn U X T j β γ :=
  h.congr_K fun _ _ _ h ↦ ite_eq_left h

/-- **`K` continued by `0` is a `2`-form** when `K` is one on the plaquettes of `X`. -/
theorem IsFormOf.restrictK_K_antisymm (hF : F.IsFormOf G a U X J) (μ ν : Fin 4) (x : Site n) :
    (F.restrictK X).K ν μ x = -(F.restrictK X).K μ ν x := by
  change (if plaqCorners x ν μ ⊆ X then F.K ν μ x else 0) =
    -(if plaqCorners x μ ν ⊆ X then F.K μ ν x else 0)
  rw [plaqCorners_comm x ν μ]
  split_ifs with hx
  · exact hF.K_antisymm x μ ν hx
  · rw [neg_zero]

/-- **The forms with the diagonal of `K` set to `0`**: `K_{μμ} = 0`, the other components and the
forms `ψ`, `p` unchanged.  The second entry `D^*_U K + D_U ψ + p` does not read the diagonal
(`Ds2_offDiag`); upstream's explicit conditions read `K_{μν}` for `μ ≠ ν` only. -/
def offDiag (F : SecondEntryForms N n) : SecondEntryForms N n :=
  ⟨fun μ ν x ↦ if μ = ν then 0 else F.K μ ν x, F.ψ, F.p⟩

omit [NeZero n] in
@[simp]
theorem offDiag_K_self (F : SecondEntryForms N n) (μ : Fin 4) (x : Site n) :
    F.offDiag.K μ μ x = 0 := by
  simp [offDiag]

omit [NeZero n] in
theorem offDiag_K_of_ne (F : SecondEntryForms N n) {μ ν : Fin 4} (h : μ ≠ ν) (x : Site n) :
    F.offDiag.K μ ν x = F.K μ ν x := by
  simp [offDiag, h]

omit [NeZero n] in
@[simp] theorem offDiag_ψ (F : SecondEntryForms N n) : F.offDiag.ψ = F.ψ := rfl

omit [NeZero n] in
@[simp] theorem offDiag_p (F : SecondEntryForms N n) : F.offDiag.p = F.p := rfl

omit [NeZero n] in
/-- `D^*_U K` does not read the diagonal of `K`. -/
@[simp]
theorem Ds2_offDiag (F : SecondEntryForms N n) (a : ℂ) (U : Config N n) :
    Ds2 a U F.offDiag.K = Ds2 a U F.K := by
  funext μ x
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs with hν
  · simp [offDiag, hν]
  · rfl

end SecondEntryForms

/-- **A second entry of the size `γ` has forms whose `K` is a `2`-form**
(`def:local-divergence-form`): `K` continued by `0` off the plaquettes of `X`. -/
theorem HasDivergenceSize.exists_K_antisymm {G : GaugeGroup N} {S : Scales}
    {U : Config N S.size} {X : Finset (Site S.size)} {j : ℕ} {β γ : ℝ}
    {J : WilsonLoop.bondsIn X → Matrix (Fin N) (Fin N) ℂ}
    (h : HasDivergenceSize G S U X j β γ J) :
    ∃ F : SecondEntryForms N S.size, F.IsFormOf G (S.spacing 0) U X J ∧
      F.IsOfSizeOn U X X j β γ ∧ ∀ μ ν x, F.K ν μ x = -F.K μ ν x :=
  let ⟨F, hF, hs⟩ := h
  ⟨F.restrictK X, hF.restrictK, hs.restrictK, hF.restrictK_K_antisymm⟩

/-- **Every representative of `def:pair-space` has forms of its second entry with `K` a
`2`-form.** -/
theorem IsPairSpaceRep.exists_isPairSpaceFormsRep {C : CubeSystem} {G : GaugeGroup N}
    {βd Br : ℝ} {j : ℕ} {X : Finset (Site C.size)} {α₀ α₁ γ₀ : ℝ} {q : PairOn N X}
    {U : SupportField G X} {A' : Form1 N C.size}
    (h : IsPairSpaceRep C G βd Br j α₀ α₁ γ₀ q U A') :
    ∃ F, IsPairSpaceFormsRep C G βd Br j α₀ α₁ γ₀ q U A' F :=
  let ⟨F, hF, hs, hK⟩ := h.size.exists_K_antisymm
  ⟨F, { h.toIsPairSpaceConfigRep with
    J_mem := h.J_mem, isFormOf := hF, isOfSizeOn := hs, K_antisymm := hK }⟩

/-! ### The quadruples `q₁` and `q_t` as upstream's -/

section Quad

variable {n : ℕ} [NeZero n] {T : SeqDom} {X : Finset (Site n)}

/-- **The quadruple `q_t` of a pair** (Core, `lem:space-admissible`): `q₁` with `X ↦ X_R + itX_I`
applied to the `1`-form `A'` (restricted to the bonds of `X`) and to the forms `K`, `ψ`, `p''`,
around the real part `U` (upstream's `Quad.mix`). -/
def pairQuadMix (h : n = SequenceAverages.N0 T) (U : Config N n) (A' : Form1 N n)
    (q : PairOn N X) (F : SecondEntryForms N n) (t : ℂ) : Quad T N :=
  Quad.mix (U.cast h) (Form1.cast h (Form1.restrictOn (· ∈ X) A')) (pairQuad h q F).K
    (pairQuad h q F).ψ (pairQuad h q F).p t

@[simp]
theorem pairQuadMix_K (h : n = SequenceAverages.N0 T) (U : Config N n) (A' : Form1 N n)
    (q : PairOn N X) (F : SecondEntryForms N n) (t : ℂ) :
    (pairQuadMix h U A' q F t).K = fun μ ν x ↦ mixMat t ((pairQuad h q F).K μ ν x) :=
  rfl

@[simp]
theorem pairQuadMix_ψ (h : n = SequenceAverages.N0 T) (U : Config N n) (A' : Form1 N n)
    (q : PairOn N X) (F : SecondEntryForms N n) (t : ℂ) :
    (pairQuadMix h U A' q F t).ψ = fun x ↦ mixMat t ((pairQuad h q F).ψ x) :=
  rfl

@[simp]
theorem pairQuadMix_p (h : n = SequenceAverages.N0 T) (U : Config N n) (A' : Form1 N n)
    (q : PairOn N X) (F : SecondEntryForms N n) (t : ℂ) :
    (pairQuadMix h U A' q F t).p = fun μ x ↦ mixMat t ((pairQuad h q F).p μ x) :=
  rfl

@[simp]
theorem pairQuadMix_U (h : n = SequenceAverages.N0 T) (U : Config N n) (A' : Form1 N n)
    (q : PairOn N X) (F : SecondEntryForms N n) (t : ℂ) :
    (pairQuadMix h U A' q F t).U = AverageHolo.moveC (U.cast h)
      ((((SequenceAverages.a0 T : ℝ) : ℂ)) •
        fun μ x ↦ mixMat t (Form1.cast h (Form1.restrictOn (· ∈ X) A') μ x)) :=
  rfl

/-- `X ↦ X_R + itX_I` is the identity at `t = 1`. -/
theorem _root_.CoreLean.WalkFamilies.mixMat_one (Y : Mat) : mixMat 1 Y = Y := by
  have hI : Complex.I * 1 * (1 / (2 * Complex.I)) = 1 / 2 := by
    field_simp
  rw [mixMat, smul_smul, hI, ← smul_add,
    show Y + Y.conjTranspose + (Y - Y.conjTranspose) = (2 : ℂ) • Y by rw [two_smul]; abel,
    smul_smul]
  norm_num

/-- **The configuration `𝐔 = e^{iaA'}U` of a pair, continued by `1`**, is the move of the continued
gauge field `U` by `A'` restricted to the bonds of `X`, on any copy of the lattice. -/
theorem PairOn.moveC_cast_eq {m : ℕ} [NeZero m] (h : n = m) {G : GaugeGroup N} {a : ℂ}
    {q : PairOn N X} {U : SupportField G X} {A' : Form1 N n}
    (hq : ∀ b, q.U b = expU ((Complex.I * a) • A' b.1.1 b.1.2) * (U b : GLN)) :
    AverageHolo.moveC ((U.extend 1).toConfig.cast h)
      (a • Form1.cast h (Form1.restrictOn (· ∈ X) A')) = q.toConfig.cast h := by
  subst h
  funext μ y
  change expU (Complex.I • a • Form1.restrictOn (· ∈ X) A' μ y) * (U.extend 1).toConfig μ y =
    q.toConfig μ y
  simp only [GField.toConfig_apply, PairOn.toConfig]
  by_cases hb : (μ, y) ∈ bondsIn X
  · rw [Form1.restrictOn_apply_of_mem _ (mem_bondsIn.1 hb), SupportField.extend_of_mem 1 U hb,
      dite_eq_left hb, hq, smul_smul]
  · rw [Form1.restrictOn_apply_of_notMem _ fun hb' ↦ hb (mem_bondsIn.2 hb'),
      SupportField.extend_of_notMem 1 U hb, dite_eq_right hb, smul_zero, smul_zero, expU_zero,
      one_mul]
    rfl

/-- **`q_1 = q₁`** (Core, `lem:space-admissible`): at `t = 1` the quadruple `q_t` of a
representative of a pair is the quadruple of the pair, `𝐔 = e^{i a₀ A'} U` on the bonds of `X`. -/
theorem IsPairSpaceConfigRep.pairQuadMix_one {C : CubeSystem} {G : GaugeGroup N} {Br : ℝ}
    {j : ℕ} {X : Finset (Site C.size)} {α₀ α₁ : ℝ} {q : PairOn N X} {U : SupportField G X}
    {A' : Form1 N C.size} {T : SeqDom} (h : C.size = SequenceAverages.N0 T)
    (ha : SequenceAverages.a0 T = C.spacing 0) (hq : IsPairSpaceConfigRep C G Br j α₀ α₁ q U A')
    (F : SecondEntryForms N C.size) :
    pairQuadMix h (U.extend 1).toConfig A' q F 1 = pairQuad h q F := by
  simp only [pairQuadMix, Quad.mix, Quad.move, mixMat_one]
  rw [ha, PairOn.moveC_cast_eq h hq.eq]
  rfl

variable {X' : Set (Tor (ellT T.L T.mT))} {h : n = SequenceAverages.N0 T}

open Classical in
/-- **`q₁` is upstream's quadruple `(𝐔, K, ψ, p'')`** (Core, `lem:space-admissible`): for forms of
the second entry of `q` with respect to `U₀`, the remainder `p''` of `q₁` is upstream's
`p + (D^*_{U₀} - D^*_𝐔)K + (D_{U₀} - D_𝐔)ψ` at upstream's interior bonds and `0` elsewhere, on a set
`X'` of the torus whose fine sites are the transported `X`. -/
theorem pairQuad_eq_upstream (hX : fineSet T X' = Site.cast h '' (X : Set (Site n)))
    (q : PairOn N X) {G : GaugeGroup N} {U₀ : Config N n} {F : SecondEntryForms N n}
    (hF : F.IsFormOf G (PairConcrete.aC T) U₀ X q.J) :
    pairQuad h q F = ⟨RetainedSmallField.pairConfig T (pairOnEquiv hX q), (F.cast h).K,
      (F.cast h).ψ, fun μ x ↦ if IsInteriorBond T (fineSet T X') μ x then
        (F.cast h).p μ x + (Ds2 (PairConcrete.aC T) (U₀.cast h) (F.cast h).K μ x -
          Ds2 (PairConcrete.aC T) (RetainedSmallField.pairConfig T (pairOnEquiv hX q))
            (F.cast h).K μ x) +
        (D0 (PairConcrete.aC T) (U₀.cast h) (F.cast h).ψ μ x -
          D0 (PairConcrete.aC T) (RetainedSmallField.pairConfig T (pairOnEquiv hX q))
            (F.cast h).ψ μ x) else 0⟩ := by
  have hU : RetainedSmallField.pairConfig T (pairOnEquiv hX q) = q.toConfig.cast h := by
    rw [pairConfig_eq_cast hX, Equiv.symm_apply_apply]
  rw [hU, pairQuad, Quad.ofForms]
  congr 1
  · subst h
    rfl
  · subst h
    rfl
  funext μ y
  rw [← Site.cast_cast_symm h y, isInteriorBond_fineSet_cast_iff hX]
  split_ifs with hb
  · rw [SecondEntryForms.cast_p_apply_cast, SecondEntryForms.cast_p_apply_cast,
      SecondEntryForms.Ds2_cast_apply_cast, SecondEntryForms.Ds2_cast_apply_cast,
      SecondEntryForms.D0_cast_apply_cast, SecondEntryForms.D0_cast_apply_cast]
    exact hF.withConfig_p hb
  · rw [SecondEntryForms.cast_p_apply_cast]
    exact SecondEntryForms.withConfig_p_of_notMem hb

end Quad

/-! ### The hypotheses of upstream's `lem:space-admissible` for our pairs -/

/-- **`Z⁻` is upstream's set of the sites at the distance `a₀` from the complement**: a site of
`X⁻` (`CubeGrid.innerSites`) for a union `X` of cubes of a grid lies in the closed union `Z` of the
cells of `X`, at the distance at least `a₀` from the complement of `Z`. -/
theorem DomainSeq.innerSites_cast_subset_interior {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    [NeZero R] (D : DomainSeq S e he R) (g : CubeGrid S.size) (F : Finset g.Idx) :
    (g.cast D.size_eq_N0).innerSites F ⊆
      {x | D.toSeqDom.ef x ∈ S.toTorus (g.unionSites F) ∧ ∀ z, z ∉ S.toTorus (g.unionSites F) →
        SequenceAverages.a0 D.toSeqDom ≤ dist (D.toSeqDom.ef x) z} := by
  intro y hy
  have hx : ∀ y', Blocks.dinf (y.cast D.size_eq_N0.symm) y' ≤ 1 → y' ∈ g.unionSites F :=
    fun y' hy' ↦ by
      refine CubeGrid.mem_unionSites.2 ?_
      rw [← CubeGrid.cubeOf_cast_cast g D.size_eq_N0]
      refine hy _ ?_
      rwa [← Site.cast_cast_symm D.size_eq_N0 y, Blocks.dinf_cast]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [D.ef_eq_emb]
    exact Scales.emb_mem_toTorus.2 (hx _ (by rw [Blocks.dinf_self]; exact zero_le_one))
  · rw [D.ef_eq_emb, D.a0_toSeqDom, ← S.eta_eq_spacing_zero]
    exact S.eta_le_dist_emb_of_forall_dinf_le_one hx hz

section Holder

variable {n : ℕ} [NeZero n] {S' : SeqDom} {h : n = SequenceAverages.N0 S'} {X : Finset (Site n)}
  {X' : Set (Tor (ellT S'.L S'.mT))} (hX : fineSet S' X' = Site.cast h '' (X : Set (Site n)))
  {F : SecondEntryForms N n} {c : ℝ}

omit [NeZero n] in
include hX in
/-- **`‖K‖_∞` over upstream's plaquettes of `X'`** of the transported forms is at most a bound
`c ≥ 0` of `K` on the plaquettes of `X`. -/
theorem sup2On_cast_le (hc : 0 ≤ c) (hF : ∀ x μ ν, plaqCorners x μ ν ⊆ X → ‖F.K μ ν x‖ ≤ c) :
    sup2On S' X' (F.cast h).K ≤ c := by
  refine (supOn_le_iff hc).2 fun ⟨μ, ν, y⟩ ⟨_, hy⟩ ↦ ?_
  obtain ⟨x, rfl⟩ : ∃ x : Site n, x.cast h = y := ⟨y.cast h.symm, Site.cast_cast_symm h y⟩
  have hp : plaqCorners x μ ν ⊆ X := (plaqIn_fineSet_cast_iff hX).1 hy
  dsimp only
  rw [SecondEntryForms.cast_K_apply_cast]
  exact hF x μ ν hp

omit [NeZero n] in
include hX in
/-- **`‖ψ‖_∞` over upstream's sites of `X'`** of the transported forms is at most a bound `c ≥ 0`
of `ψ` on `X`. -/
theorem sup0On_cast_le (hc : 0 ≤ c) (hF : ∀ x ∈ X, ‖F.ψ x‖ ≤ c) :
    sup0On S' X' (F.cast h).ψ ≤ c := by
  refine (supOn_le_iff hc).2 fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ : y ∈ Site.cast h '' (X : Set (Site n)) := hX ▸ hy
  rw [SecondEntryForms.cast_ψ_apply_cast]
  exact hF x hx

include hX in
/-- **The Hölder number of `K` over upstream's pairs of sites of `X'`** (`holder2On`) of the
transported forms, along the transported configuration, is at most a Hölder constant `c ≥ 0` of
`K` on `X` (`HolderBoundOn` with the cells `plaqCell`).  A pair of sites of upstream's number has
its box of cells in `X'` as a set of real points, so the sites of the box lie in `X`, and the
terms are those of `HolderBoundOn` along the transport. -/
theorem holder2On_cast_le {V : Config N n} {j : ℕ} {β : ℝ} (hc : 0 ≤ c)
    (hF : HolderBoundOn V X X (S'.L ^ j) (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (fun i ↦ F.K i.1 i.2) c β) :
    holder2On S' X' j (V.cast h) β (F.cast h).K ≤ c := by
  subst h
  rw [plaqCell_eq_squareOffsets] at hF
  rw [SecondEntryForms.cast_rfl, Config.cast_rfl]
  exact hF.holderNormOn_le (hX.trans (Set.image_id' _)).subset (fun _ ↦ squareOffsets_nonempty _ _)
    (fun _ ↦ by simp [squareOffsets]) hc fun _ _ _ hP ↦ hP.2

include hX in
/-- **The Hölder number of the gradient over upstream's pairs of sites of `X'`**
(`holderGradOn`) of a transported `1`-form, along a transported configuration, is at most a
Hölder constant `c ≥ 0` of the gradient `D_{V,μ} A_ν` on `X` (`HolderBoundOn` with the cells
`plaqCell`); as `holder2On_cast_le`. -/
theorem holderGradOn_cast_le {V : Config N n} {A : Form1 N n} {j : ℕ} {β : ℝ} (hc : 0 ≤ c)
    (hF : HolderBoundOn V X X (S'.L ^ j) (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (fun i ↦ Dfw (PairConcrete.aC S') V i.1 (A i.2)) c β) :
    holderGradOn S' X' j (V.cast h) β (Form1.cast h A) ≤ c := by
  subst h
  rw [plaqCell_eq_squareOffsets] at hF
  rw [Form1.cast_rfl, Config.cast_rfl]
  exact hF.holderNormOn_le (hX.trans (Set.image_id' _)).subset (fun _ ↦ squareOffsets_nonempty _ _)
    (fun _ ↦ by simp [squareOffsets]) hc fun _ _ _ hP ↦ hP

include hX in
/-- **The Hölder number of `ψ` over upstream's pairs of sites of `X'`** (`holder0On`) of the
transported forms, along the transported configuration, is at most a Hölder constant `c ≥ 0` of
`ψ` on `X` (`HolderBoundOn` with the cells `siteCell`); as `holder2On_cast_le`. -/
theorem holder0On_cast_le {V : Config N n} {j : ℕ} {β : ℝ} (hc : 0 ≤ c)
    (hF : HolderBoundOn V X X (S'.L ^ j) (fun _ : Unit ↦ siteCell) (fun _ ↦ F.ψ) c β) :
    holder0On S' X' j (V.cast h) β (F.cast h).ψ ≤ c := by
  subst h
  have hcell : (fun _ : Unit ↦ siteCell) =
      fun _ ↦ ((siteOffsets : Finset (Fin 4 → ℤ)) : Set (Fin 4 → ℤ)) := by
    funext _
    ext z
    simp [siteCell, siteOffsets]
  rw [hcell] at hF
  rw [SecondEntryForms.cast_rfl, Config.cast_rfl]
  exact hF.holderNormOn_le (hX.trans (Set.image_id' _)).subset (fun _ ↦ siteOffsets_nonempty)
    (fun _ ↦ by simp [siteOffsets]) hc fun _ _ _ hP ↦ hP

include hX in
/-- **`‖p‖_∞` over upstream's interior bonds of `X'`** of the transported forms is at most a bound
`c ≥ 0` of `p` on the interior bonds of `X`. -/
theorem supInteriorOn_cast_le (hc : 0 ≤ c) (hF : ∀ b ∈ innerBondsIn X, ‖F.p b.1 b.2‖ ≤ c) :
    supInteriorOn S' X' (F.cast h).p ≤ c := by
  refine (supOn_le_iff hc).2 fun b hy ↦ ?_
  obtain ⟨μ, y⟩ := b
  obtain ⟨x, rfl⟩ : ∃ x : Site n, x.cast h = y := ⟨y.cast h.symm, Site.cast_cast_symm h y⟩
  have hy' : IsInteriorBond S' (fineSet S' X') μ (x.cast h) := hy
  have hb : (μ, x) ∈ innerBondsIn X := (isInteriorBond_fineSet_cast_iff hX).1 hy'
  change ‖(F.cast h).p μ (x.cast h)‖ ≤ c
  rw [SecondEntryForms.cast_p_apply_cast]
  exact hF (μ, x) hb

end Holder

section Bridge

variable [NeZero N] {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
  (D : DomainSeq C.toScales C.eM he R) {G : GaugeGroup N} {X : Finset (Site C.size)}
  {Br α₀ α₁ βd γ₀ : ℝ} {j : ℕ} {q : PairOn N X}

omit [NeZero N] in
/-- **The gauges of the condition (i) are upstream's `BoxGaugeG`** (Core, `def:pair-space`(i),
`eq:pair-space-real`): a box of upstream's condition (i) on the closed union of the cells of `X`
(`PairBox`) is the grid box of its box of the covering space (`CoverGridBox.toCoverBox`), a union
of cubes of `π_j` with sides of at most `20 L M a_j` and with its sites in `X`, whose gauge
(`HasGaugeOn`, with values in `𝔤`) is upstream's.  The converse of
`PairSpaceRep.hasGaugeOn_box`. -/
theorem IsPairSpaceConfigRep.boxGaugeG {U : SupportField G X} {A' : Form1 N C.size}
    (hq : IsPairSpaceConfigRep C G Br j α₀ α₁ q U A') {B : CoverGridBox}
    (hB : PairBox D.toSeqDom (C.toTorus X) j B) :
    BoxGaugeG G D.toSeqDom ((U.extend 1).toConfig.cast D.size_eq_N0) j B
      (boxSide D.toSeqDom j B / sp D.toSeqDom.L D.toSeqDom.k j * Br * α₀) := by
  set σ := boxWidth D.toSeqDom j
  have hσodd : Odd σ := RetainedSmallField.boxWidth_odd D.toSeqDom j
  -- the box of the covering space of the grid box
  set B' := B.toCoverBox σ
  have hB' : B'.IsUnionOfCubes (C.L ^ (C.eM + j)) := by
    rw [← D.boxWidth_toSeqDom]
    exact B.toCoverBox_isUnionOfCubes
  have hside : B'.side ≤ 20 * C.L * C.M * C.L ^ j := by
    rw [B.side_toCoverBox hσodd.pos]
    calc σ * Finset.univ.sup B.cells ≤ σ * (20 * C.L) :=
          Nat.mul_le_mul_left _ (Finset.sup_le fun μ _ ↦ hB.1 μ)
      _ = 20 * C.L * C.M * C.L ^ j := by
          rw [show σ = C.L ^ (C.eM + j) from D.boxWidth_toSeqDom j, pow_add, CubeSystem.M]
          ring
  have hsites : B'.sites = B.fineSites σ 0 := B.sites_toCoverBox hσodd
  have hX : ∀ z ∈ B'.sites, ofs 0 z ∈ X := fun z hz ↦ by
    have h : reduceCover _ z ∈ D.toSeqDom.ef ⁻¹' C.toTorus X :=
      box_site_mem D.toSeqDom hB (hsites ▸ hz)
    rw [D.ef_preimage_toTorus X, reduceCover_eq_cast_ofs D.size_eq_N0] at h
    obtain ⟨y, hy, e⟩ := h
    rwa [← Site.cast_injective D.size_eq_N0 e]
  obtain ⟨v, A, h₁, h₂⟩ := hq.box B' hB' hside hX
  -- the bound of upstream's statement is ours
  have hK : boxSide D.toSeqDom j B / sp D.toSeqDom.L D.toSeqDom.k j * Br * α₀ =
      B'.side * C.spacing 0 / C.spacing j * Br * α₀ := by
    have h := CoverBox.boxSide_toGridBox D.toSeqDom rfl B.toCoverBox_isUnionOfCubes
      (B.toCoverBox_len_div_pos hσodd.pos)
    rw [B.toGridBox_toCoverBox hσodd.pos, D.a0_toSeqDom] at h
    rw [h, D.sp_toSeqDom]
  have hs (z : Fin 4 → ℤ) (hz : z ∈ B.fineSites σ 0) : z ∈ B'.sites := hsites ▸ hz
  rw [hK]
  refine ⟨fun z ↦ (v z : GLN), A, fun z _ ↦ (v z).2,
    fun μ z hz hz' ↦ (h₁ μ z (hs z hz) (hs _ hz')).1, fun μ z hz hz' ↦ ?_,
    fun μ z hz hz' ↦ ?_, fun μ ν z h₀ h₁' h₂' h₃ ↦ ?_⟩
  · rw [reduceCover_eq_cast_ofs D.size_eq_N0, Config.cast_apply_cast, D.a0_toSeqDom, smul_smul]
    exact (h₁ μ z (hs z hz) (hs _ hz')).2.1
  · rw [D.sp_toSeqDom]
    exact (h₁ μ z (hs z hz) (hs _ hz')).2.2
  · rw [D.sp_toSeqDom, D.a0_toSeqDom]
    exact h₂ μ ν z (hs z h₀) (hs _ h₂') (hs _ h₁') (hs _ h₃)

omit [NeZero N] in
/-- **Forms of the second entry are upstream's `DivergenceFormsOn`** (Core,
`def:local-divergence-form`): on the closed union of the cells of `X`, transported forms of the
second entry of a pair of the size `γ₀ ≥ 0` (`IsFormOf`, `IsOfSizeOn`) take their values in
`𝔤^c`, satisfy `eq:divergence-form` at upstream's interior bonds and the five bounds
`eq:local-divergence-size`. -/
theorem SecondEntryForms.IsFormOf.divergenceFormsOn (hG : G.LieInput) {V : Config N C.size}
    {F : SecondEntryForms N C.size} (hF : F.IsFormOf G (C.spacing 0) V X q.J)
    (hs : F.IsOfSizeOn V X X j βd γ₀) (hγ₀ : 0 ≤ γ₀) :
    DivergenceFormsOn D.toSeqDom hG βd (C.toTorus X) (V.cast D.size_eq_N0) j γ₀
      (formValue D.toSeqDom (C.toTorus X) (pairOnEquiv (D.ef_preimage_toTorus X) q).2)
      (F.cast D.size_eq_N0).K (F.cast D.size_eq_N0).ψ (F.cast D.size_eq_N0).p := by
  have hX := D.ef_preimage_toTorus X
  have hj := pow_pos (C.spacing_pos j) 2
  have hcast (y : Site (SequenceAverages.N0 D.toSeqDom)) :
      ∃ x : Site C.size, x.cast D.size_eq_N0 = y :=
    ⟨y.cast D.size_eq_N0.symm, Site.cast_cast_symm _ y⟩
  refine ⟨fun μ ν y _ hy ↦ ?_, fun y hy ↦ ?_, fun μ y hy ↦ ?_, fun μ y hy ↦ ?_, ?_, ?_, ?_, ?_,
    ?_, fun μ ν y _ hy ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hcast y
    rw [SecondEntryForms.cast_K_apply_cast]
    exact hF.K_mem x μ ν ((plaqIn_fineSet_cast_iff hX).1 hy)
  · obtain ⟨x, hx, rfl⟩ : y ∈ Site.cast D.size_eq_N0 '' (X : Set (Site C.size)) := hX ▸ hy
    rw [SecondEntryForms.cast_ψ_apply_cast]
    exact hF.ψ_mem x hx
  · obtain ⟨x, rfl⟩ := hcast y
    rw [SecondEntryForms.cast_p_apply_cast]
    exact hF.p_mem _ ((isInteriorBond_fineSet_cast_iff hX).1 hy)
  · obtain ⟨x, rfl⟩ := hcast y
    have hb := (isInteriorBond_fineSet_cast_iff hX).1 hy
    have e := formValue_apply_cast hX (pairOnEquiv hX q).2 μ x
    rw [dite_eq_left (innerBondsIn_subset_bondsIn X hb)] at e
    rw [e, pairOnEquiv_apply_snd hX, Equiv.symm_apply_apply, hF.eq _ hb, PairConcrete.aC,
      D.a0_toSeqDom, SecondEntryForms.Ds2_cast_apply_cast, SecondEntryForms.D0_cast_apply_cast,
      SecondEntryForms.cast_p_apply_cast]
  · rw [D.sp_toSeqDom, ← le_div_iff₀' hj]
    refine sup2On_cast_le hX (by positivity) fun x μ ν hp ↦ ?_
    rw [le_div_iff₀' hj]
    exact hs.K_le x (hp (mem_plaqCorners_self x μ ν)) μ ν hp
  · rw [D.sp_toSeqDom, ← le_div_iff₀' hj]
    exact holder2On_cast_le hX (by positivity) hs.K_holder
  · rw [D.sp_toSeqDom, ← le_div_iff₀' hj]
    refine sup0On_cast_le hX (by positivity) fun x hx ↦ ?_
    rw [le_div_iff₀' hj]
    exact hs.ψ_le x hx hx
  · rw [D.sp_toSeqDom, ← le_div_iff₀' hj]
    exact holder0On_cast_le hX (by positivity) hs.ψ_holder
  · have hj₃ := pow_pos (C.spacing_pos j) 3
    rw [D.sp_toSeqDom, ← le_div_iff₀' hj₃]
    refine supInteriorOn_cast_le hX (by positivity) fun b hb ↦ ?_
    rw [le_div_iff₀' hj₃]
    exact hs.p_le b hb (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)).1
  · obtain ⟨x, rfl⟩ := hcast y
    rw [SecondEntryForms.cast_K_apply_cast, SecondEntryForms.cast_K_apply_cast]
    exact hF.K_antisymm x μ ν ((plaqIn_fineSet_cast_iff hX).1 hy)

end Bridge

/-! ### `lem:space-admissible` -/

/-- **The setting of `lem:space-admissible`** (Core, `lem:space-admissible`, `def:unit-walks`) for
a step at the scale `n` of the sequence of domains `D`: `L ≥ 28` and `Ω_{n+2} = ∅`; walks of the
block size `M_w = L^{m_w}` and the radius `R_W` with `(20 + 2R_W) L M_w ≤ M`; the numbers
`c'_Γ ≤ c_Γ ≤ c_E ≤ c_cube ≤ 1/48` of the local domains; the exponents `0 < β ≤ β_d < 1`; and the
constants `α₀, α₁, γ₀ > 0`, `B_r ≥ 1` of the space of pairs with `4MB_rα₀ + 2α₁ < Lc'_Γ` and
`7γ₀ < γ` (`eq:space-admissible`). -/
structure SpaceAdmissibleSetting {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
    (D : DomainSeq C.toScales C.eM he R) (n mw RW : ℕ)
    (ccube cE cGam cGam' γ β βd Br α₀ α₁ γ₀ : ℝ) : Prop where
  /-- `L ≥ 28`. -/
  L_ge : 28 ≤ C.L
  /-- `Ω_{n+2} = ∅`: the step is the last one of the domain. -/
  Ω_eq_empty : D.Ω (n + 2) = ∅
  /-- `(20 + 2R_W) L M_w ≤ M`. -/
  walk_le : (20 + 2 * RW) * C.L * C.L ^ mw ≤ C.M
  /-- `c'_Γ ≤ c_Γ`. -/
  cGam'_le : cGam' ≤ cGam
  /-- `c_Γ ≤ c_E`. -/
  cGam_le : cGam ≤ cE
  /-- `c_E ≤ c_cube`. -/
  cE_le : cE ≤ ccube
  /-- `c_cube ≤ 1/48`. -/
  ccube_le : ccube ≤ 1 / 48
  /-- `0 < β`. -/
  β_pos : 0 < β
  /-- `β ≤ β_d`. -/
  β_le : β ≤ βd
  /-- `β_d < 1`. -/
  βd_lt : βd < 1
  /-- `B_r ≥ 1`. -/
  Br_ge : 1 ≤ Br
  /-- `α₀ > 0`. -/
  α₀_pos : 0 < α₀
  /-- `α₁ > 0`. -/
  α₁_pos : 0 < α₁
  /-- `γ₀ > 0`. -/
  γ₀_pos : 0 < γ₀
  /-- `4MB_rα₀ + 2α₁ < Lc'_Γ` (`eq:space-admissible`). -/
  lt_cGam' : 4 * C.M * Br * α₀ + 2 * α₁ < C.L * cGam'
  /-- `7γ₀ < γ` (`eq:space-admissible`). -/
  lt_γ : 7 * γ₀ < γ

/-- **The setting of `lem:space-admissible` at a step of the walks**: a step as in the Core
(`IsWalkStep`, with `L ≥ 28`) on the sequence `D`, with numbers `d` of the local domains below the
threshold `c ≤ 1/48` (`WalkNumbers.IsSmall`, as `exists_isStepWalks` provides them) and the radius
`R_W = 200L` of the walks, is the setting of `lem:space-admissible` for the constants of the space
of pairs and the exponents which satisfy its remaining conditions. -/
theorem IsWalkStep.toSpaceAdmissibleSetting {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ}
    [NeZero R] {D : DomainSeq C.toScales C.eM he R} {L mw Rw n : ℕ} {ϱ : ℝ} (hL : 28 ≤ L)
    (hw : IsWalkStep L mw ϱ Rw D.toSeqDom n) {d : WalkNumbers} {c a : ℝ} (hd : d.IsSmall c a)
    (hc : c ≤ 1 / 48) {γ β βd Br α₀ α₁ γ₀ : ℝ} (hβ : 0 < β) (hββd : β ≤ βd) (hβd : βd < 1)
    (hBr : 1 ≤ Br) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hγ₀ : 0 < γ₀)
    (hcGam' : 4 * C.M * Br * α₀ + 2 * α₁ < C.L * d.cGam') (hγ : 7 * γ₀ < γ) :
    SpaceAdmissibleSetting D n mw (200 * C.L) d.ccube d.cE d.cGam d.cGam' γ β βd Br α₀ α₁ γ₀ := by
  have hCL : C.L = L := hw.L_eq
  subst hCL
  refine ⟨hL, ?_, hw.walkBlock_le, hd.cGam'_le, hd.cGam_le, hd.cE_le, hd.ccube_le.trans hc, hβ,
    hββd, hβd, hBr, hα₀, hα₁, hγ₀, hcGam', hγ⟩
  rw [← Scales.toTorus_eq_empty_iff, ← DomainSeq.toSeqDom_Ω]
  exact hw.Ω_eq_empty

section SpaceAdmissible

variable {G : GaugeGroup N} [NeZero N] {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq C.toScales C.eM he R} {n : ℕ} {hn : n + 1 ≤ C.k}
  {F : Finset (C.pi (n + 1) hn).Idx} {βd Br α₀ α₁ γ₀ : ℝ}
  {q : PairOn N ((C.pi (n + 1) hn).unionSites F)}
  {U : SupportField G ((C.pi (n + 1) hn).unionSites F)}
  {A' : Form1 N C.size} {Fm : SecondEntryForms N C.size}
  {mw RW : ℕ} {hmw : mw ≤ (oldSeq D.toSeqDom n).mM}
  {hC : RetainedBaseCells (oldSeq D.toSeqDom n) mw}
  {hM : 12 ≤ (walkSeq D.toSeqDom n mw hmw hC).L ^ (walkSeq D.toSeqDom n mw hmw hC).mM}
  {hR : 12 * (walkSeq D.toSeqDom n mw hmw hC).L ≤ (walkSeq D.toSeqDom n mw hmw hC).R}
  {ΩD : Set (Tor (ellT (walkSeq D.toSeqDom n mw hmw hC).L (walkSeq D.toSeqDom n mw hmw hC).mT))} [Fact (D.toSeqDom.IsWide ΩD)]
  (hD : GridDirichlet (walkSeq D.toSeqDom n mw hmw hC) hM hR ΩD)
  {ccube cE cGam cGam' γ β : ℝ} {RX : ℕ}
  (hG : G.LieInput) (hs : SpaceAdmissibleSetting D n mw RW ccube cE cGam cGam' γ β βd Br α₀ α₁ γ₀)
  (hF : (C.pi (n + 1) hn).unionSites F ⊆ D.Ω (n + 1))
  (hq : IsPairSpaceFormsRep C G βd Br (n + 1) α₀ α₁ γ₀ q U A' Fm)

include hG hs hF hq in
/-- **`lem:space-admissible`** (Core): in the setting of a step at the scale `n`
(`SpaceAdmissibleSetting`), let `Z` be a union of cubes `F` of `π_{n+1}` in `Ω_{n+1}` and
`(U, A')` a representative of a pair `(𝐔, 𝐉)` on the bonds of `Z` with the conditions (i)–(iii)
of `def:pair-space` at the scale `n + 1` and forms `K`, `ψ`, `p` of its second entry
(`IsPairSpaceFormsRep`, with the Hölder exponent `β_d ≥ β`).  Then on `Z⁻`:

* `q₁ = (𝐔, K, ψ, p'')` (`pairQuad`) is admissible for `𝔔_{ΓX}` (upstream's `QGamXT`) and for
  `𝔔_X` (upstream's `QXT`);
* for every `t ∈ ℂ` with `4MB_rα₀ + 2(1 + |t|)α₁ < Lc'_Γ` and `7(1 + |t|)γ₀ < γ`, the quadruple
  `q_t` (`pairQuadMix`) is admissible for `𝔔_{ΓX}`.

Proved from upstream's `WalkFamilies.space_admissible_T`, which since upstream's 157941db asks no
condition on the size of the torus beyond the Core's, and the bridges of its hypotheses. -/
theorem admissible_pairQuad :
    WalkFamilies.Admissible hD RW (QGamXT G ccube cE RX cGam RW n cGam' γ β)
        (((C.pi (n + 1) hn).cast D.size_eq_N0).innerSites F) (pairQuad D.size_eq_N0 q Fm) ∧
      WalkFamilies.Admissible hD RW (QXT G ccube cE RX γ β)
        (((C.pi (n + 1) hn).cast D.size_eq_N0).innerSites F) (pairQuad D.size_eq_N0 q Fm) ∧
      ∀ t : ℂ, 4 * C.M * Br * α₀ + 2 * (1 + ‖t‖) * α₁ < C.L * cGam' → 7 * (1 + ‖t‖) * γ₀ < γ →
        WalkFamilies.Admissible hD RW (QGamXT G ccube cE RX cGam RW n cGam' γ β)
          (((C.pi (n + 1) hn).cast D.size_eq_N0).innerSites F)
          (pairQuadMix D.size_eq_N0 (U.extend 1).toConfig A' q Fm t) := by
  have hX := D.ef_preimage_toTorus ((C.pi (n + 1) hn).unionSites F)
  have hUr := SupportField.supportedConfigValue_toSupportedOfEq hX U
  have hMc : (C.M : ℝ) = (C.L : ℝ) ^ C.eM := by simp [CubeSystem.M]
  have hL0 : (0 : ℝ) < C.L := by exact_mod_cast (by have := hs.L_ge; omega : 0 < C.L)
  have hc' : 0 < cGam' := by
    have : 0 < 4 * (C.M : ℝ) * Br * α₀ + 2 * α₁ := by
      have : (0 : ℝ) < C.M := by rw [hMc]; positivity
      have := hs.α₀_pos
      have := hs.α₁_pos
      have : (0 : ℝ) < Br := by linarith [hs.Br_ge]
      positivity
    exact pos_of_mul_pos_right (this.trans hs.lt_cGam') hL0.le
  have hα' : ∀ s : ℝ, 4 * (C.M : ℝ) * Br * α₀ + s * α₁ < C.L * cGam' →
      4 * (D.toSeqDom.L : ℝ) ^ D.toSeqDom.mM * Br * α₀ + s * α₁ < D.toSeqDom.L * cGam' :=
    fun s h ↦ by
      change 4 * (C.L : ℝ) ^ C.eM * Br * α₀ + s * α₁ < C.L * cGam'
      rwa [← hMc]
  have hΩ' : D.toSeqDom.Ω (n + 2) = ∅ := by
    change C.toTorus (D.Ω (n + 2)) = ∅
    rw [hs.Ω_eq_empty, Scales.toTorus_empty]
  have key := space_admissible_T G hG D.toSeqDom n hs.L_ge (by change n < C.k; omega) hΩ' mw
    RW hmw hs.walk_le hC hM hR hD ccube cE cGam cGam' γ β βd RX hc' hs.cGam'_le hs.cGam_le
    hs.cE_le hs.ccube_le (by linarith [hs.γ₀_pos, hs.lt_γ]) hs.β_pos hs.β_le hs.βd_lt _
    (Scales.toTorus_mono hF) (D.isCubeUnion_gridSide_toTorus_unionSites _ F) α₀ α₁ γ₀ Br
    hs.α₀_pos hs.α₁_pos hs.γ₀_pos hs.Br_ge (hα' 2 hs.lt_cGam') hs.lt_γ (pairOnEquiv hX q)
    (U.toSupportedOfEq hX)
    (restrictForm D.toSeqDom _ (Form1.cast D.size_eq_N0 A')) (Fm.cast D.size_eq_N0).K
    (Fm.cast D.size_eq_N0).ψ (Fm.cast D.size_eq_N0).p
    (hq.toIsPairSpaceConfigRep.upstream_eq D) (SupportField.toSupportedOfEq_mem hX U)
    (fun _ hB ↦ hUr ▸ hq.toIsPairSpaceConfigRep.boxGaugeG D hB)
    (hq.toIsPairSpaceConfigRep.upstream_form_mem D)
    (hq.toIsPairSpaceConfigRep.upstream_sup1On_le D hs.α₁_pos.le)
    (hUr ▸ hq.toIsPairSpaceConfigRep.upstream_supGradOn_le D hs.α₁_pos.le)
    (hUr ▸ hq.isFormOf.divergenceFormsOn D hG hq.isOfSizeOn hs.γ₀_pos.le)
    (SecondEntryForms.cast_K_antisymm _ hq.K_antisymm)
  have hZm := D.innerSites_cast_subset_interior (C.pi (n + 1) hn) F
  have hF' : Fm.IsFormOf G (PairConcrete.aC D.toSeqDom) (U.extend 1).toConfig _ q.J := by
    rw [PairConcrete.aC, D.a0_toSeqDom]
    exact hq.isFormOf
  -- The quadruples live on the walk sequence, whose fine lattice is that of `D.toSeqDom`.
  have hq₁ :=
    pairQuad_eq_upstream (T := walkSeq D.toSeqDom n mw hmw hC) (h := D.size_eq_N0) hX q hF'
  refine ⟨?_, ?_, fun t ht h7t ↦ ?_⟩
  · convert key.1.mono hZm using 1
    rw [hUr]
    exact hq₁
  · convert key.2.1.mono hZm using 1
    rw [hUr]
    exact hq₁
  · convert (key.2.2 t (hα' _ ht) h7t).mono hZm using 1
    unfold pairQuadMix
    rw [hq₁, hUr, formValue_restrictForm_cast hX]
    rfl


include hG hs hF hq in
/-- **`lem:space-admissible`, the local domains `𝔔_X`**: `q₁` is admissible on `Z⁻` for `𝔔_X`. -/
theorem admissible_qXT_pairQuad :
    WalkFamilies.Admissible hD RW (QXT G ccube cE RX γ β)
      (((C.pi (n + 1) hn).cast D.size_eq_N0).innerSites F) (pairQuad D.size_eq_N0 q Fm) :=
  (admissible_pairQuad hD hG hs hF hq).2.1

include hG hs hF hq in
/-- **`lem:space-admissible`, the quadruples `q_t`**: for `4MB_rα₀ + 2(1 + |t|)α₁ < Lc'_Γ` and
`7(1 + |t|)γ₀ < γ`, `q_t` is admissible on `Z⁻` for `𝔔_{ΓX}`. -/
theorem admissible_pairQuadMix {t : ℂ} (ht : 4 * C.M * Br * α₀ + 2 * (1 + ‖t‖) * α₁ < C.L * cGam')
    (h7t : 7 * (1 + ‖t‖) * γ₀ < γ) :
    WalkFamilies.Admissible hD RW (QGamXT G ccube cE RX cGam RW n cGam' γ β)
      (((C.pi (n + 1) hn).cast D.size_eq_N0).innerSites F)
      (pairQuadMix D.size_eq_N0 (U.extend 1).toConfig A' q Fm t) :=
  (admissible_pairQuad hD hG hs hF hq).2.2 t ht h7t

end SpaceAdmissible

end WilsonLoop

end CoreLean
