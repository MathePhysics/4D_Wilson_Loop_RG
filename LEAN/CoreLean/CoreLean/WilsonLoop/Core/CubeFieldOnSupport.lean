module

public import CoreLean.WilsonLoop.Core.ChainFieldsNonempty
public import CoreLean.WilsonLoop.Core.ComplexAxialMinimiser
public import CoreLean.WilsonLoop.Core.ParameterFieldOnSupport
public import CoreLean.WilsonLoop.Core.RPartLink

/-!
# The fields on cubes at the parameters one

`Core/ParameterFieldOnSupport.lean` compares the field with parameters equal to one with the
background field of a support, on the torus of a sequence.  Here the comparison is read on the cubes
of `π_n`, for the fields of `def:chain-fields` and the forms of `def:chain-pair`(ii).

## Main statements

* `DomainSeq.mem_retainedLayerBonds_toTorus_iff`: the bonds of the layers in a set of sites.
* `DomainSeq.torusCubes_parameterCubes_eq`: if no parameter vanishes, the cubes with a parameter are
  all cubes which do not lie in the centre.
* `DomainSeq.exists_paramCubeField_eq_complexAxialForm`: at the pair `(U, J(U))` of a gauge field
  which is regular on a support `W`, with the parameters one, the field of `def:chain-fields` is the
  form `𝓗(𝖻(V, V₀))` of `def:chain-pair`(ii) on `W`.

## References

* Core `def:chain-fields`, `eq:chain-field`, `def:chain-pair`(ii), `thm:background-field`(ii),
  `lem:nested-dirichlet`, `prop:chain-real`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies
  RetainedVariational RetainedUnit BlockFormDirichlet PairConcrete RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The function `𝓗°(s; 𝔟)` reads the parameters of `σ` only.** -/
theorem ParameterFamilies.field_congr_param {T : SeqDom} {hG : G.LieInput} {m n : ℕ} {κ : ℝ}
    {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))}
    {σ : Finset (Tor (ellT T.L T.mT))} {s s' : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N}
    {𝔟 : LBond T → Mat} (hs : ∀ c ∈ σ, s c = s' c) : E.field Yc σ s Φ 𝔟 = E.field Yc σ s' Φ 𝔟 := by
  simp only [field, solution, sourceSolution, force, operators, extendParam_congr hs]

namespace DomainSeq

variable {C : CubeSystem} {e R n : ℕ} {he : e ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e he R}
  {hn : n ≤ C.k} {A₀ : Finset (C.pi n hn).Idx} {s : (C.pi n hn).Idx → ℂ}

/-- **The bonds of the layers in a set of sites** (Core, `def:support`): a bond of the layers is one
of the set of the torus which belongs to `W` if and only if the centres of its ends lie in `W`. -/
theorem mem_retainedLayerBonds_toTorus_iff {S : Scales} {e R : ℕ} {he : e ≤ S.mT}
    [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)} {c : LBond D.toSeqDom} :
    c ∈ retainedLayerBonds D.toSeqDom (S.toTorus W) ↔
      (c.1.2.2, D.lbondSite c) ∈ S.bondsWithin c.scale c.2.1 W := by
  have e : D.toLBond c.2.1 _ (D.mem_layerBonds_lbondSite c) = c := D.layerBondEquiv.right_inv c
  have h := D.toLBond_mem_retainedLayerBonds_iff (W := W) c.2.1 _ (D.mem_layerBonds_lbondSite c)
  rw [e, ← DomainSeq.ef_preimage_toTorus] at h
  exact mem_retainedLayerBonds_ef_image_preimage_iff.symm.trans (h.trans Scales.mem_bondsWithin.symm)

/-- **If no parameter vanishes, the cubes with a parameter are all cubes which do not lie in the
centre** (Core `def:parameter-operators`(i)). -/
theorem torusCubes_parameterCubes_eq (hs : ∀ i ∉ A₀, s i ≠ 0) :
    (D.torusCubes (CubeSystem.parameterCubes A₀ s) : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))) =
      WalkFamilies.paramCubes (S := D.toSeqDom) C.eM n (D.torusRegion A₀) := by
  refine D.torusCubes_subset_paramCubes.antisymm fun c hc ↦ ?_
  have hside := piSide_eq_sp (T := D.toSeqDom) C.eM n
  obtain ⟨i, rfl⟩ := (C.mem_lat_iff_exists_centre
    (CubeSystem.le_of_le_k hn le_rfl : C.eM + n ≤ C.mT + C.k)).1 (hside ▸ hc.1)
  have hi : i ∉ A₀ := fun hi ↦ hc.2 (by
    rw [hside]
    refine Set.Subset.trans ?_ (C.toTorus_unionSites
      (CubeSystem.le_of_le_k hn le_rfl : C.eM + n ≤ C.mT + C.k) A₀).ge
    exact Set.subset_biUnion_of_mem (u := fun j ↦ cell _ (C.emb ((C.pi n hn).centre j))) hi)
  exact mem_coe.2 (mem_image.2 ⟨i, CubeSystem.mem_parameterCubes.2 ⟨hi, hs i hi⟩, rfl⟩)

/-- **At the parameters one the field of a pair on cubes is the background field of a support**
(Core, `def:chain-fields` at the parameters `(1, …, 1)`, `def:chain-pair`(ii), in the proof of
`prop:r-local-terms`(i)).  For a block size of the walks above a cutoff `w₀`, and given `κ`, `γ` and
`B₆`, there is `c > 0` with the following property.

Let `D` be a sequence with `Ω_j = ∅` for `j > n` and a large block size, and let the families, with
the block size of the walks, have the Dirichlet domain `Ω_D ⊆ W`, and let `W' ⊇ W` contain the
neighbourhoods of the walk cubes.  Let the gauge field `U` be a base of the background field on `W`
for its data `V₀`, regular on `W'` with a constant `α ≤ c`, on a polydisc with the radius `ρ ≤ c`.
Let `V` be complex data whose rows against `V₀` lie in this polydisc and which agree with `V₀` on
the bonds which are not bonds of the layers in `Ω_D`.  Then the field at the pair `(U', J(U'))`, with
the parameters one off the centre and with the constraint field `𝖻(V, V₀)`, is `𝓗(𝖻(V, V₀))`, for
every configuration `U'` with values in `Gᶜ` which is `U` on the bonds in `W'`. -/
theorem exists_paramCubeField_eq_complexAxialForm [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) (R₀ : SeqDom) (hL : 28 ≤ R₀.L) :
    ∃ w₀ : ℕ, ∀ W : LocalisationWalkConstants R₀.L, w₀ ≤ W.w → ∀ {κ γ B₆ : ℝ}, 0 < κ → 0 < γ →
    0 ≤ B₆ → ∃ c > 0, ∀ {C : CubeSystem}, C.L = R₀.L → ∀ {e R n : ℕ} {he : e ≤ C.mT} [NeZero R]
      {D : DomainSeq C.toScales e he R} {hn : n ≤ C.k}, (∀ j, n < j → D.toSeqDom.Ω j = ∅) →
    27 ≤ R → (20 + 2 * (200 * R₀.L)) * R₀.L * R₀.L ^ W.w * R₀.L ≤ R₀.L ^ e →
    ∀ (hw : W.w ≤ e) {E : ParameterFamilies (D.reblock W.w hw).toSeqDom hG C.eM n κ},
      W.IsSupplied γ E →
    ∀ {Ws Wp : Finset (Site C.size)}, E.ΩD ⊆ C.toTorus Ws → Ws ⊆ Wp →
      IsWalkSupport D.toSeqDom n W.w (200 * R₀.L + 1) E.ΩD (D.toSeqDom.ef ⁻¹' C.toTorus Wp) →
    ∀ {U : GField G C.size} {α : ℝ}, 0 ≤ α → α ≤ c →
      RetainedBaseFieldBounds (S := D.toSeqDom) hG (D.toSeqDom.ef ⁻¹' C.toTorus Wp)
        (U.toConfig.cast D.size_eq_N0) α →
    ∀ {V₀ : Data G C.toScales} {a₀v ρ : ℝ}, 0 ≤ ρ → ρ ≤ c →
      D.IsSupportBackgroundBase hG Ws a₀v V₀ U ρ B₆ →
      (∀ c ∈ retainedLayerBonds D.toSeqDom (C.toTorus Ws),
        V₀.toLayer D c = layerData D.toSeqDom (U.toConfig.cast D.size_eq_N0) c) →
    ∀ {U' : Config N C.size}, (∀ μ x, U' μ x ∈ G.complexified) →
      (∀ b ∈ bondsIn Wp, U' b.1 b.2 = U.toConfig b.1 b.2) →
    ∀ {A₀ : Finset (C.pi n hn).Idx} {s : (C.pi n hn).Idx → ℂ}, (∀ i ∉ A₀, s i = 1) →
    ∀ {V : LBond D.toSeqDom → Matˣ}, WilsonLoop.layerRows V (V₀.toLayer D) ∈
        rowPolydiscC G (LBond D.toSeqDom) ρ →
      (∀ c, ‖((V c * (V₀.toLayer D c)⁻¹ : Matˣ) : Mat) - 1‖ < 1) →
      (∀ c ∉ retainedLayerBonds D.toSeqDom E.ΩD, V c = V₀.toLayer D c) →
    ∀ {𝔟 : LBond D.toSeqDom → Mat},
      (∀ c ∈ retainedLayerBonds D.toSeqDom E.ΩD,
        𝔟 c = principalConstraintField D.toSeqDom V (V₀.toLayer D) c) →
      (∀ c ∉ retainedLayerBonds D.toSeqDom E.ΩD, 𝔟 c = 0) →
      (D.reblock W.w hw).paramCubeField E A₀ s
          (PairFrame.ofPair U' (current (C.spacing 0 : ℂ) hG U')) 𝔟 =
        D.complexAxialForm hG Ws V₀ U ρ B₆ V := by
  obtain ⟨w₀, h₀⟩ := ParameterFamilies.exists_field_one_eq_landauFamily hG R₀ hL
  refine ⟨w₀, fun W hW κ γ B₆ hκ hγ hB₆ ↦ ?_⟩
  obtain ⟨c, hc, h⟩ := h₀ W hW hκ hγ hB₆
  refine ⟨c, hc, ?_⟩
  intro C hCL e R n he _ D hn hΩ hR hb hw E hE Ws Wp hΩW hWp hWs U α hα hαc hUb V₀ a₀v ρ hρ hρc hbase hV₀ U' hU'
    hUU' A₀ s hs V hV hV1 hVoff 𝔟 h𝔟 h𝔟₀
  have hJ : Form1.cast D.size_eq_N0 (current (C.spacing 0 : ℂ) hG U') =
      current (aC D.toSeqDom) hG (U'.cast D.size_eq_N0) := by
    rw [form1_cast_current, aC, D.a0_toSeqDom]
  have hmoved : retainedBackgroundMovedData (V₀.toLayer D) (WilsonLoop.layerRows V (V₀.toLayer D)) = V :=
    funext fun c ↦ expU_I_smul_layerRows_mul (hV1 c)
  have key := h hΩ hCL hn hR hb hw (retained_base_cells hw) hE hΩW (Scales.toTorus_mono hWp) hWs
    ((LatticeKappa.isGField_cast _).2 U.isGField_toConfig) hα hαc hUb hρ hρc hV₀
    hbase.isLandauFamilyOn_supportBackgroundField (U' := U'.cast D.size_eq_N0)
    (fun μ x ↦ by rw [Config.cast_apply_eq]; exact hU' μ _)
    (fun μ x hx hx' ↦ by
      rw [D.ef_preimage_toTorus, Site.mem_image_cast, mem_coe] at hx hx'
      rw [Site.cast_add, Site.cast_unit] at hx'
      rw [Config.cast_apply_eq, Config.cast_apply_eq]
      exact hUU' (μ, _) (mem_bondsIn.2 ⟨hx, hx'⟩))
    ((D.reblock W.w hw).torusCubes_parameterCubes_eq (A₀ := A₀) (s := s) fun i hi ↦ by
      rw [hs i hi]; exact one_ne_zero) hV
    (fun c hc ↦ by
      rw [WilsonLoop.layerRows, hVoff c hc]
      exact congrFun (layerRows_self (V₀.toLayer D)) c)
    (𝔟 := 𝔟) (fun c hc ↦ by rw [h𝔟 c hc, retainedBackgroundConstraint, hmoved]) h𝔟₀
  have hq : (PairFrame.ofPair U' (current (C.spacing 0 : ℂ) hG U')).toQuad
      (D.reblock W.w hw) = Quad.ofPair (S := (D.reblock W.w hw).toSeqDom)
        (U'.cast D.size_eq_N0) (current (aC D.toSeqDom) hG (U'.cast D.size_eq_N0)) :=
    congrArg (Quad.ofPair (S := (D.reblock W.w hw).toSeqDom) _) hJ
  have hs' : ∀ c ∈ (D.reblock W.w hw).torusCubes (CubeSystem.parameterCubes A₀ s),
      (D.reblock W.w hw).torusParameters s c = 1 :=
    fun c hc ↦ hs _ (gridIndex_notMem_of_mem_torusCubes hc)
  refine congrArg (Form1.cast D.size_eq_N0.symm) (Eq.trans ?_ key)
  refine (ParameterFamilies.framedField_one (E := E)).trans ?_
  rw [hq]
  exact ParameterFamilies.field_congr_param hs'

end DomainSeq

end CoreLean.WilsonLoop

end
