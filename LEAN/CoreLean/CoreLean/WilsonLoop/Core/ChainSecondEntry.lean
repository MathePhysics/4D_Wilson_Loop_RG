module

public import CoreLean.WilsonLoop.Core.ChainFieldsNonempty
public import CoreLean.WilsonLoop.Core.ChainPairDomains
public import CoreLean.WilsonLoop.Core.WilsonPartLocality

/-!
# The first two fields of the chain read the pairs, and not their frames

The fields with parameters are formed at a pair `(𝐔, 𝐉)` in a frame `(W, K, ψ, p; k)`, where
`𝐔 = W^k` and `𝐉 = Ad_k(D^*K + Dψ + p)` (Core `def:chain-entries`(i)).
`DomainSeq.paramCubeField_eq` compares two frames which write the second entry in one divergence
form.  By `lem:second-entry`(i) the terms of the walks read the second entry only, so the forms are
not read either.  This file proves it for the fields on the cubes of `π_n`, for frames whose
transition has values in `G`, as at the real pairs.  So the fields `𝐇₃` and `𝐇₂` of the chain are
functions of the pairs: at a real pair they are the same in the frame `(c, 0, 0, J(c); 1)` and in
any other frame of the pair `(c, J(c))` with a transformation in `G`.

## Main definitions

* `PairFrame.SamePairOn`: two frames of one pair on a set `X` of sites.  The configurations of the
  pairs agree on the bonds of `X`, and the second entries at the interior bonds of `X`, those whose
  six plaquettes lie in `X`.

## Main statements

* `PairFrame.samePairOn_ofPair`: a frame with a transformation in `G` is a frame of the pair which
  the frame `(𝐔, 0, 0, 𝐉; 1)` gives.
* `DomainSeq.paramCubeField_eq_of_samePairOn`: the field with parameters is the same in two frames
  of one pair on its cubes.
* `Label.AreSmallOld.firstField_eq_of_samePairOn`, `.secondField_eq_of_samePairOn`: the same for the
  fields `𝐇₃` and `𝐇₂` of the chain.
* `Label.AreSmallOld.AreBodyFrames.first_samePairOn`: two frames of the pair `(c₃, 𝕁₃)` of the chain
  of the body are frames of one pair on `𝖻_X^{∼2}`.
* `Label.AreSmallOld.bodySecondField_eq_of_areBodyFrames`: so the field `𝐇₂` of the body depends
  neither on the frame of the pair of `𝐇₃` nor on that of its own pair.

## Implementation notes

* **The transition** `k'⁻¹k` has values in `G`, and not only in `Gᶜ` with `‖Ad‖ ≤ 16`.  The proof
  carries the forms of the first frame to the second one.  The quadruple so obtained has the
  configuration of the second frame, and the sizes of its forms are those of the first frame only if
  the transition preserves the norms.
* **The configuration** of one of the frames has to have values in `Gᶜ` on the bonds of the cubes,
  since `lem:second-entry` is a statement on such quadruples.  Admissibility alone does not state it
  for all bonds of the cubes.

## References

* Core `lem:second-entry`(i), `eq:same-second-entry`, `def:chain-entries`(i), `def:chain-fields`,
  `prop:parameter-field`(iv), (vi), `def:wilson-part`, `prop:lumped-real`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceAverages SequenceIndex WalkFamilies

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Frames of one pair -/

namespace PairFrame

variable {m : ℕ} [NeZero m] {G : GaugeGroup N} {a : ℂ} {X X' : Finset (Site m)}
  {F F' : PairFrame N m}

/-- **Two frames of one pair on a set `X` of sites** (Core `def:chain-entries`(i),
`eq:same-second-entry`): the configurations of the pairs agree on the bonds of `X`, the second
entries agree at the bonds whose six plaquettes lie in `X`, and the transition of the frames has
values in `G`.  Nothing is asked of the entries `K`, `ψ`, `p` themselves. -/
structure SamePairOn (G : GaugeGroup N) (a : ℂ) (X : Finset (Site m)) (F F' : PairFrame N m) :
    Prop where
  /-- The configurations of the pairs agree on the bonds of `X`. -/
  config : EqOnBondsIn X F.pairConfig F'.pairConfig
  /-- The second entries of the pairs agree at the interior bonds of `X`. -/
  entry : ∀ b ∈ innerBondsIn X, F.pairEntry a b.1 b.2 = F'.pairEntry a b.1 b.2
  /-- The transition has values in `G`. -/
  transition : ∀ x ∈ X, (F'.gauge x)⁻¹ * F.gauge x ∈ G.carrier

/-- Frames of one pair on `X` are frames of one pair on every subset. -/
theorem SamePairOn.mono (h : SamePairOn G a X F F') (hX : X' ⊆ X) : SamePairOn G a X' F F' where
  config := h.config.mono hX
  entry b hb := h.entry b (innerBondsIn_mono hX hb)
  transition x hx := h.transition x (hX hx)

/-- **A frame with a transformation in `G` is a frame of the pair in the frame `(𝐔, 0, 0, 𝐉; 1)`**:
the two frames of the pairs of the chain which occur at the real pairs (Core
`def:chain-entries`(i)). -/
theorem samePairOn_ofPair (hF : ∀ x ∈ X, F.gauge x ∈ G.carrier) :
    SamePairOn G a X F (ofPair F.pairConfig (F.pairEntry a)) where
  config := (pairConfig_ofPair F.pairConfig (F.pairEntry a)).symm ▸ EqOnBondsIn.refl _ _
  entry _ _ := (congrFun₂ (pairEntry_ofPair F.pairConfig (F.pairEntry a) a) _ _).symm
  transition x hx := by simpa [ofPair] using hF x hx

end PairFrame

/-! ### The field on the cubes -/

namespace DomainSeq

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {C : CubeSystem} {e R n : ℕ}
  {he : e ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e he R} {hn : n ≤ C.k} {κ : ℝ}
  {E : ParameterFamilies D.toSeqDom hG C.eM n κ} {A₀ B B' : Finset (C.pi n hn).Idx}
  {s s' : (C.pi n hn).Idx → ℂ} {F F' : PairFrame N C.size}
  {𝔧 𝔧' : Form1 N C.size} {𝔟 𝔟' : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

omit [NeZero N] in
/-- The interior bonds of a set of sites on the torus of a sequence are its interior bonds on the
lattice. -/
theorem mem_innerBondsIn_of_isInteriorBond {X : Finset (Site C.size)} {μ : Fin 4}
    {x : Site (SequenceAverages.N0 D.toSeqDom)}
    (hx : RetainedSmallField.IsInteriorBond D.toSeqDom {x | x.cast D.size_eq_N0.symm ∈ X} μ x) :
    (μ, x.cast D.size_eq_N0.symm) ∈ innerBondsIn X := by
  have key {m : ℕ} [NeZero m] (h : m = C.size) {x : Site m}
      (hx : ∀ ν, ν ≠ μ → LatticePaths.PlaqIn {x | x.cast h ∈ X} μ ν x ∧
        LatticePaths.PlaqIn {x | x.cast h ∈ X} μ ν (x - unit _ ν)) :
      (μ, x.cast h) ∈ innerBondsIn X := by
    subst h
    refine mem_innerBondsIn.2 fun ν hν ↦ ?_
    rw [← plaqIn_coe_iff, ← plaqIn_coe_iff, LatticePaths.plaqIn_comm,
      LatticePaths.plaqIn_comm (μ := ν)]
    exact hx ν hν
  exact key _ hx.2

variable (D) in
omit [NeZero N] in
/-- Two frames of one pair on a set of sites give two quadruples of one pair on upstream's
lattice. -/
theorem _root_.CoreLean.WilsonLoop.PairFrame.SamePairOn.gauge_toQuad {X : Finset (Site C.size)}
    (h : PairFrame.SamePairOn G (C.spacing 0 : ℂ) X F F') :
    ParameterFamilies.SamePairOn {x | x.cast D.size_eq_N0.symm ∈ X}
      ((F.toQuad D).gauge (F.toGauge D)) ((F'.toQuad D).gauge (F'.toGauge D)) where
  config μ x hx hx' := by
    rw [Set.mem_ofPred_eq, Site.cast_add_unit] at hx'
    have := h.config (μ, x.cast D.size_eq_N0.symm) (mem_bondsIn.2 ⟨hx, hx'⟩)
    change F.gauge _ * F.config.cast _ μ x * (F.gauge _)⁻¹ =
      F'.gauge _ * F'.config.cast _ μ x * (F'.gauge _)⁻¹
    rw [Config.cast_apply_eq, Config.cast_apply_eq, Site.cast_add_unit]
    exact this
  entry μ x hx := by
    have key (F : PairFrame N C.size) : ((F.toQuad D).gauge (F.toGauge D)).J μ x =
        F.pairEntry (C.spacing 0 : ℂ) μ (x.cast D.size_eq_N0.symm) := by
      have hF := congrFun₂ (PairFrame.pairEntry_eq_cast D F) μ x
      rw [Form1.cast_apply_eq] at hF
      rw [J_gauge, hF]
    rw [key, key]
    exact h.entry (μ, x.cast D.size_eq_N0.symm) (mem_innerBondsIn_of_isInteriorBond hx)

/-- **The field `𝓗°(s; 𝔟)` reads the pair on its cubes, and not its frame** (Core
`lem:second-entry`(i), `prop:parameter-field`(iv), (vi)): it is the same in two frames of one pair
on the cubes of the centre and of the parameters, for the same parameters and the same data at the
bonds of the layers which begin in these cubes.  The frames may write the second entry in different
divergence forms. -/
theorem paramCubeField_eq_of_samePairOn [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hE : E.IsPairFunction) (h : D.IsCubeFieldDefined E A₀ s F B)
    (h' : D.IsCubeFieldDefined E A₀ s' F' B') (hs : ∀ i ∉ A₀, s i = s' i)
    (hF : PairFrame.SamePairOn G (C.spacing 0 : ℂ)
      ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)) F F')
    (hU : ∀ b ∈ bondsIn ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)),
      F'.config b.1 b.2 ∈ G.complexified)
    (hbb : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) → 𝔟 c = 𝔟' c)
    (h𝔟 : D.IsSmallCubeData E A₀ s F 16 𝔟) (h𝔟' : D.IsSmallCubeData E A₀ s' F' 1 𝔟') :
    D.paramCubeField E A₀ s F 𝔟 = D.paramCubeField E A₀ s' F' 𝔟' := by
  have hc := CubeSystem.parameterCubes_congr hs
  have h₁ := h'.isDefinedAt
  unfold IsSmallCubeData at h𝔟 h𝔟'
  rw [← hc] at h₁ h𝔟'
  rw [paramCubeField, paramCubeField, ← hc]
  refine congrArg _ (hE.framedField_eq h.isDefinedAt h₁ ?_ ?_ ?_
    (fun c hc ↦ hs _ (gridIndex_notMem_of_mem_torusCubes hc))
    (fun c hc ↦ hbb c (centre_mem_of_mem_region hc)) h𝔟 h𝔟') <;> rw [ySigma_torusRegion]
  · exact hF.gauge_toQuad D
  · exact fun x hx ↦ hF.transition _ hx
  · intro μ x hx hx'
    rw [Set.mem_ofPred_eq, Site.cast_add_unit] at hx'
    change F'.config.cast _ μ x ∈ _
    rw [Config.cast_apply_eq]
    exact hU (μ, _) (mem_bondsIn.2 ⟨hx, hx'⟩)

/-- **The function `𝓗_𝔧(s; 𝔟)` with a source reads the pair on its cubes, and not its frame** (Core
`lem:second-entry`(i), `prop:parameter-field`(iv), (vi), (vii)): it is the same in two frames of one
pair on the cubes of the centre and of the parameters, for the same parameters and the same data and
source there.  The frames may write the second entry in different divergence forms. -/
theorem paramCubeSourceField_eq_of_samePairOn [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hE : E.IsPairFunction) (h : D.IsCubeFieldDefined E A₀ s F B)
    (h' : D.IsCubeFieldDefined E A₀ s' F' B') (hs : ∀ i ∉ A₀, s i = s' i)
    (hF : PairFrame.SamePairOn G (C.spacing 0 : ℂ)
      ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)) F F')
    (hU : ∀ b ∈ bondsIn ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)),
      F'.config b.1 b.2 ∈ G.complexified)
    (hj : ∀ μ, ∀ x ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s), 𝔧 μ x = 𝔧' μ x)
    (hbb : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) → 𝔟 c = 𝔟' c)
    (h𝔟 : D.IsSmallCubeSource E A₀ s F 16 𝔧 𝔟) (h𝔟' : D.IsSmallCubeSource E A₀ s' F' 1 𝔧' 𝔟') :
    D.paramCubeSourceField E A₀ s F 𝔧 𝔟 = D.paramCubeSourceField E A₀ s' F' 𝔧' 𝔟' := by
  have hc := CubeSystem.parameterCubes_congr hs
  have h₁ := h'.isDefinedAt
  unfold IsSmallCubeSource at h𝔟 h𝔟'
  rw [← hc] at h₁ h𝔟'
  rw [paramCubeSourceField, paramCubeSourceField, ← hc]
  refine congrArg _ (hE.framedSourceSolution_eq h.isDefinedAt h₁ ?_ ?_ ?_
    (fun c hc ↦ hs _ (gridIndex_notMem_of_mem_torusCubes hc)) (fun μ x hx ↦ ?_)
    (fun c hc ↦ hbb c (centre_mem_of_mem_region hc)) h𝔟 h𝔟')
  · rw [ySigma_torusRegion]
    exact hF.gauge_toQuad D
  · rw [ySigma_torusRegion]
    exact fun x hx ↦ hF.transition _ hx
  · rw [ySigma_torusRegion]
    intro μ x hx hx'
    rw [Set.mem_ofPred_eq, Site.cast_add_unit] at hx'
    change F'.config.cast _ μ x ∈ _
    rw [Config.cast_apply_eq]
    exact hU (μ, _) (mem_bondsIn.2 ⟨hx, hx'⟩)
  · rw [ParameterFamilies.region, ← torusRegion_fieldCubes, D.ef_mem_torusRegion] at hx
    rw [Form1.cast_apply_eq, Form1.cast_apply_eq]
    exact hj μ _ hx

end DomainSeq

/-! ### The fields of the chain -/

open scoped Label

namespace Label.AreSmallOld

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L}

section Chain

variable {𝔫 : StageNumbers C G} {𝔟 : BoundaryParams C G} {hG : G.LieInput}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s κ : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Y : Finset (C.pi n ℓ.ord_le).Idx}
  {W₀ W₀' : ComplexData N C.toScales} {U U' : Config N C.size}
  {t t' : (C.pi n ℓ.ord_le).Idx → ℂ} {F F' : PairFrame N C.size}

/-- **The field `𝐇₃` reads the pair in `Y`, and not its frame** (Core, after `def:chain-fields`,
with `lem:second-entry`(i)). -/
theorem firstField_eq_of_samePairOn {eW : ℕ} {hw : eW ≤ C.eM}
    {E : ParameterFamilies newWalkSeq[h𝒳, hL, hw].toSeqDom hG C.eM n κ} (hE : E.IsPairFunction)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (h : newWalkSeq[h𝒳, hL, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t F (Cubes.shrink 1 Y))
    (h' : newWalkSeq[h𝒳, hL, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t' F' (Cubes.shrink 1 Y))
    (hs : ∀ i ∉ ℓ.chainFieldCentre P.toOperationParams 𝒳 Y, t i = t' i)
    (hF : PairFrame.SamePairOn G (C.spacing 0 : ℂ) ((C.pi n ℓ.ord_le).unionSites Y) F F')
    (hU : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y), F'.config b.1 b.2 ∈ G.complexified)
    (h𝔟 : newWalkSeq[h𝒳, hL, hw].IsSmallCubeData E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t F 16
        (h𝒳.firstFieldRows hL 𝔫 R s z hw F.pairConfig))
    (h𝔟' : newWalkSeq[h𝒳, hL, hw].IsSmallCubeData E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t' F' 1
        (h𝒳.firstFieldRows hL 𝔫 R s z hw F'.pairConfig)) :
    h𝒳.firstField hL 𝔫 R s z Y t E F = h𝒳.firstField hL 𝔫 R s z Y t' E F' :=
  have hsub := unionSites_fieldCubes_subset h.parameters
  DomainSeq.paramCubeField_eq_of_samePairOn hE h h' hs (hF.mono hsub)
    (fun b hb ↦ hU b (bondsIn_mono hsub hb))
    (fun _ hc ↦ firstFieldRows_congr hY hF.config (hsub hc)) h𝔟 h𝔟'

/-- **The field `𝐇₂` reads the pairs in `Y₃`, and not the frame of `(c₃, 𝕁₃)`** (Core, after
`def:chain-fields`, with `lem:second-entry`(i)), here `Y`, for configurations `𝐔` which agree there
and the same reference data in the boxes in `Y₃`. -/
theorem secondField_eq_of_samePairOn {eW : ℕ} {hw : eW ≤ 𝔟.eMc}
    {E : ParameterFamilies outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom hG C.eM n κ}
    (hE : E.IsPairFunction) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (h : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t F (Cubes.shrink 1 Y))
    (h' : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t' F' (Cubes.shrink 1 Y))
    (hs : ∀ i ∉ ℓ.chainFieldCentre P.toOperationParams 𝒳 Y, t i = t' i)
    (hW : ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ ℓ.treatedBoxBonds P X, W₀ n b.1 b.2 = W₀' n b.1 b.2)
    (hUU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y) U U')
    (hF : PairFrame.SamePairOn G (C.spacing 0 : ℂ) ((C.pi n ℓ.ord_le).unionSites Y) F F')
    (hU : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y), F'.config b.1 b.2 ∈ G.complexified)
    (h𝔟 : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsSmallCubeData E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t F 16
        (h𝒳.secondFieldRows hL 𝔟 hw W₀ U F.pairConfig))
    (h𝔟' : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsSmallCubeData E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t' F' 1
        (h𝒳.secondFieldRows hL 𝔟 hw W₀' U' F'.pairConfig)) :
    h𝒳.secondField hL 𝔟 Y t E W₀ U F = h𝒳.secondField hL 𝔟 Y t' E W₀' U' F' :=
  have hsub := unionSites_fieldCubes_subset h.parameters
  DomainSeq.paramCubeField_eq_of_samePairOn hE h h' hs (hF.mono hsub)
    (fun b hb ↦ hU b (bondsIn_mono hsub hb))
    (fun _ hc ↦ secondFieldRows_congr hY hW hUU hF.config (hsub hc)) h𝔟 h𝔟'

end Chain

/-! ### The chain of the body -/

section Body

variable {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
  {κ : ℝ} {E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ} {F F' : PairFrame N C.size}
  {f f' : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
  {t : ℓ.ChainParameters} {𝔣 𝔣' : ChainFrames N C.size}

omit [ConnectedSpace G.carrier] in
/-- **Two frames of the pair `(c₃, 𝕁₃)` of the body are frames of one pair on `𝖻_X^{∼2}`** (Core
`def:chain-entries`(i)), if their transformations have values in `G`, for two frames `F` and `F'` of
one pair of the body in which `𝐇₃` is one form. -/
theorem AreBodyFrames.first_samePairOn (hX : X ∈ 𝒳)
    (B : h𝒳.AreBodyFrames hL 𝔫 R s X 𝒵 E F f t 𝔣)
    (B' : h𝒳.AreBodyFrames hL 𝔫 R s X 𝒵 E F' f' t 𝔣')
    (hUU : EqOnBondsIn (ℓ.bodyDomain X 2) F.pairConfig F'.pairConfig)
    (h₃ : h𝒳.bodyFirstField hL 𝔫 R s X 𝒵 E F t = h𝒳.bodyFirstField hL 𝔫 R s X 𝒵 E F' t)
    (hg : ∀ x ∈ ℓ.bodyDomain X 2, 𝔣.first.gauge x ∈ G.carrier)
    (hg' : ∀ x ∈ ℓ.bodyDomain X 2, 𝔣'.first.gauge x ∈ G.carrier) :
    PairFrame.SamePairOn G (C.spacing 0 : ℂ) (ℓ.bodyDomain X 2) 𝔣.first 𝔣'.first := by
  have hc : h𝒳.bodyFirstConfig hL 𝔫 R s X 𝒵 E F f t =
      h𝒳.bodyFirstConfig hL 𝔫 R s X 𝒵 E F' f' t :=
    firstConfig_pairArguments_congr hX hUU fun _ _ ↦ by rw [h₃]
  exact
    { config := (hc ▸ B.first_config).trans B'.first_config.symm
      entry := fun b hb ↦ (hc ▸ B.first_entry b hb).trans (B'.first_entry b hb).symm
      transition := fun x hx ↦ G.carrier.mul_mem (G.carrier.inv_mem (hg' x hx)) (hg x hx) }

/-- **The field `𝐇₂` of the body reads the pair of the body, and not the frames** (Core
`def:wilson-part`, `def:chain-fields`, with `lem:second-entry`(i)): it is the same for two frames
`F` and `F'` of one pair on `𝖻_X^{∼2}` in which `𝐇₃` is one form
(`Label.AreSmallOld.firstField_eq_of_samePairOn`), and for any two frames of `(c₃, 𝕁₃)` with
transformations in `G`, in which the field is defined with small data.  In particular it is the
field in the frame `(c₃, 0, 0, J(c₃); 1)`. -/
theorem bodySecondField_eq_of_areBodyFrames (hE : E.outer.IsPairFunction) (hX : X ∈ 𝒳)
    (B : h𝒳.AreBodyFrames hL 𝔫 R s X 𝒵 E F f t 𝔣)
    (B' : h𝒳.AreBodyFrames hL 𝔫 R s X 𝒵 E F' f' t 𝔣')
    (hUU : EqOnBondsIn (ℓ.bodyDomain X 2) F.pairConfig F'.pairConfig)
    (h₃ : h𝒳.bodyFirstField hL 𝔫 R s X 𝒵 E F t = h𝒳.bodyFirstField hL 𝔫 R s X 𝒵 E F' t)
    (hg : ∀ x ∈ ℓ.bodyDomain X 2, 𝔣.first.gauge x ∈ G.carrier)
    (hg' : ∀ x ∈ ℓ.bodyDomain X 2, 𝔣'.first.gauge x ∈ G.carrier)
    (hU : ∀ b ∈ bondsIn (ℓ.bodyDomain X 2), 𝔣'.first.config b.1 b.2 ∈ G.complexified)
    (h : outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, E.eW_le].IsCubeFieldDefined E.outer
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 (ℓ.bodyCubes X 2)) t.s₂ 𝔣.first
        (Cubes.shrink 1 (ℓ.bodyCubes X 2)))
    (h' : outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, E.eW_le].IsCubeFieldDefined E.outer
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 (ℓ.bodyCubes X 2)) t.s₂ 𝔣'.first
        (Cubes.shrink 1 (ℓ.bodyCubes X 2)))
    (h𝔟 : outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, E.eW_le].IsSmallCubeData E.outer
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 (ℓ.bodyCubes X 2)) t.s₂ 𝔣.first 16
        (h𝒳.secondFieldRows hL 𝔫.toBoundaryParams E.eW_le
          (h𝒳.pairArguments hL 𝔫 R s 𝒵 F.pairConfig f 0 0 0).cutReference F.pairConfig
            𝔣.first.pairConfig))
    (h𝔟' : outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, E.eW_le].IsSmallCubeData E.outer
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 (ℓ.bodyCubes X 2)) t.s₂ 𝔣'.first 1
        (h𝒳.secondFieldRows hL 𝔫.toBoundaryParams E.eW_le
          (h𝒳.pairArguments hL 𝔫 R s 𝒵 F'.pairConfig f' 0 0 0).cutReference F'.pairConfig
            𝔣'.first.pairConfig)) :
    h𝒳.bodySecondField hL 𝔫 R s X 𝒵 E F f t 𝔣 =
      h𝒳.bodySecondField hL 𝔫 R s X 𝒵 E F' f' t 𝔣' := by
  refine secondField_eq_of_samePairOn hE (h𝒳.subset_bodyCubes hX (by norm_num)) h h'
    (fun _ _ ↦ rfl) (fun X' hX' hsub b hb ↦ ?_) hUU (B.first_samePairOn hX B' hUU h₃ hg hg') hU
      h𝔟 h𝔟'
  obtain rfl := h𝒳.eq_of_subset_bodyCubes hX (by norm_num) hX' hsub
  exact cutReference_pairArguments_congr hX (hUU.mono unionSites_subset_bodyDomain) hb

end Body

end Label.AreSmallOld

end CoreLean.WilsonLoop
