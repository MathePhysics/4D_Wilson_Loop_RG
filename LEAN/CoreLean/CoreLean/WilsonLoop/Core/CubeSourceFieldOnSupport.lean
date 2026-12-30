module

public import CoreLean.WilsonLoop.Core.CubeFieldOnSupport
public import CoreLean.WilsonLoop.Core.SourceFieldOnSupport

/-!
# The field with a source on cubes at the parameters one

`Core/SourceFieldOnSupport.lean` compares the function `𝓗_𝔧` with parameters equal to one with the
solution of the fixed-point equation on a support, on the torus of a sequence.  Here the comparison
is read on the cubes of `π_n`, for the third field of `def:chain-fields`.

## Main statements

* `DomainSeq.exists_paramCubeSourceField_eq_solution`: at the pair `(U', J(U'))`, where `U'` is a
  gauge field `U` near a support, with the parameters one, the field with the source `𝔧` is
  `𝓗(𝔟; G̃𝔧)` for the pair `(U, J(U))`.

## References

* Core `def:chain-fields`, `eq:chain-field`, `eq:cut-source`, `def:operator-triple`,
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

/-- **The solution `𝓗(μ; f)` reads the data `μ` on the bonds of the layers in `Ω_D` only** (Core,
`def:operator-triple`). -/
theorem retainedNestedDirichletSolution_congr_rows {S : SeqDom} (hG : G.LieInput)
    {Ω : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
    {J f : Form1 N (SequenceAverages.N0 S)}
    {C : Form1 N (SequenceAverages.N0 S) → retainedLayerBonds S Ω → Mat}
    {F : Form1 N (SequenceAverages.N0 S) → Form1 N (SequenceAverages.N0 S) →
      Form1 N (SequenceAverages.N0 S)} {μ μ' : LBond S → Mat}
    (h : ∀ c ∈ retainedLayerBonds S Ω, μ c = μ' c) :
    retainedNestedDirichletSolution hG Ω U J C F μ f =
      retainedNestedDirichletSolution hG Ω U J C F μ' f := by
  have hH : dirichletH0 hG Ω U μ = dirichletH0 hG Ω U μ' := by
    rw [← WalkLocal.dirichletH0_extend_restrict hG U μ,
      ← WalkLocal.dirichletH0_extend_restrict hG U μ']
    exact congrArg (fun X ↦ dirichletH0 hG Ω U (retainedLayerExtendL Ω X))
      (funext fun c ↦ h c.val c.property)
  unfold retainedNestedDirichletSolution
  rw [hH]

namespace ParameterFamilies

variable {T : SeqDom} {hG : G.LieInput} {m n : ℕ} {κ : ℝ} {E : ParameterFamilies T hG m n κ}
  {Yc : Set (Tor (ellT T.L T.mT))} {σ : Finset (Tor (ellT T.L T.mT))}
  {s s' : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N} {𝔧 : Form1 N (SequenceAverages.N0 T)}
  {𝔟 𝔟' : LBond T → Matrix (Fin N) (Fin N) ℂ}

/-- **The function `𝓗_𝔧(s; 𝔟)` reads the parameters of `σ` only.** -/
theorem sourceSolution_congr_param (hs : ∀ c ∈ σ, s c = s' c) :
    (E.sourceSolution Yc σ s Φ 𝔧 𝔟).val = (E.sourceSolution Yc σ s' Φ 𝔧 𝔟).val := by
  simp only [sourceSolution, force, operators, extendParam_congr hs]

/-- With the trivial frame the function with a source is `𝓗_𝔧(s; 𝔟)`. -/
theorem framedSourceSolution_one :
    E.framedSourceSolution Yc σ s Φ 1 𝔧 𝔟 = (E.sourceSolution Yc σ s Φ 𝔧 𝔟).val := by
  have h : gaugeRow (1 : Site (SequenceAverages.N0 T) → Matˣ)⁻¹ 𝔟 = 𝔟 :=
    funext fun c ↦ by rw [gaugeRow, inv_one, Pi.one_apply, Ad_one]
  have h' : AdF1 (1 : Site (SequenceAverages.N0 T) → Matˣ)⁻¹ 𝔧 = 𝔧 := by
    rw [inv_one]
    exact AdF1_one 𝔧
  rw [framedSourceSolution, h, h']
  exact AdF1_one _

/-- **The function `𝓗_𝔧(s; 𝔟)` reads the data on the rows of `Z(σ)` only.** -/
theorem sourceSolution_congr_data
    (h : ∀ c : LBond T, c.1.2.1 ∈ ZSigma E.hD m n Yc σ → 𝔟 c = 𝔟' c) :
    E.sourceSolution Yc σ s Φ 𝔧 𝔟 = E.sourceSolution Yc σ s Φ 𝔧 𝔟' := by
  have h' : rowsOf (ZSigma E.hD m n Yc σ) 𝔟 = rowsOf (ZSigma E.hD m n Yc σ) 𝔟' :=
    funext fun c ↦ h c.val c.property
  rw [sourceSolution, sourceSolution, h']

/-- **The rows which the families read lie in the support of the walks** (Core `def:support`), with
the neighbours of their first ends, for the sequence with the block size of the walks. -/
theorem exists_mem_of_mem_ZSigma {Q : SeqDom} {w RW : ℕ} (hQ : ∀ j, n < j → Q.Ω j = ∅)
    (hw : w ≤ Q.mM) (hC : RetainedBaseCells Q w)
    {E : ParameterFamilies (retainedBaseReblock Q w hw hC) hG m n κ}
    {Z : Set (Site (SequenceAverages.N0 Q))} (hZ : IsWalkSupport Q n w RW E.ΩD Z)
    {Yc σ : Set (Tor (ellT Q.L Q.mT))} {z : Tor (ellT Q.L Q.mT)}
    (hz : z ∈ ZSigma E.hD m n Yc σ) :
    ∃ x ∈ Z, Q.ef x = z ∧ ∀ μ, x + unit _ μ ∈ Z := by
  obtain ⟨S, rfl⟩ : ∃ S, Q = oldSeq S n := ⟨Q, (oldSeq_eq_self hQ).symm⟩
  have hZ' : IsWalkSupport S n w RW E.ΩD Z :=
    ⟨hZ.near_domain, fun j hj hjn x v hv hd ↦ hZ.near_layer j hj hjn x v
      (by rw [oldSeq_Ω_le S hjn]; exact hv) hd⟩
  obtain ⟨q, hq, -, x, hx, hxz⟩ := hz
  have hsub := hZ'.enl_subset hq (Nat.zero_le _)
  exact ⟨x, hsub (enl_mono q (by norm_num) hx), hxz,
    fun μ ↦ hsub (enl_mono q (by norm_num) (enl_add_unit hx μ))⟩

end ParameterFamilies

namespace DomainSeq

/-- **At the parameters one the field with a source on cubes is `𝓗(𝔟; G̃𝔧)`** (Core,
`def:chain-fields`, the third field at the parameters `(1, …, 1)`, in the proof of
`prop:r-local-terms`(i)).  For a block size of the walks above a cutoff `w₀`, and given `κ`, `γ` and
the radius `a` of a pair, there is `c > 0` with the following property.

Let `D` be a sequence with `Ω_j = ∅` for `j > n` and a large block size, let the families, with the
block size of the walks, have the Dirichlet domain `Ω_D`, and let `W'` contain the neighbourhoods of
the walk cubes.  Let the gauge field `U` be regular on `W'` with a constant `α ≤ c`, and `C'`, `F`
the linearising map and the fixed point of the pair `(U, J(U))` on `Ω_D` for the radius `a`.  Then
for all data `𝔟` which have values in `𝔤ᶜ` and satisfy `a_j‖𝔟‖ ≤ ρ` on the bonds of the layers in
`W'`, and all sources `𝔧` with `‖G̃𝔧‖_{∞,*} ≤ ρ`, `ρ ≤ c`, the field at the pair `(U', J(U'))`, with
the parameters one off the centre, is `𝓗(𝔟; G̃𝔧)`, for every configuration `U'` with values in `Gᶜ`
which is `U` on the bonds in `W'`.  The families read the data beyond `Ω_D`, near the walk cubes, and
the solution reads them on the bonds of the layers in `Ω_D` only: there they may be replaced by any
data `𝔟₁` with the same values. -/
theorem exists_paramCubeSourceField_eq_solution [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) (R₀ : SeqDom) (hL : 28 ≤ R₀.L) :
    ∃ w₀ : ℕ, ∀ W : LocalisationWalkConstants R₀.L, w₀ ≤ W.w → ∀ {κ γ a : ℝ}, 0 < κ → 0 < γ →
    0 < a → ∃ c > 0, ∀ {C : CubeSystem}, C.L = R₀.L → ∀ {e R n : ℕ} {he : e ≤ C.mT} [NeZero R]
      {D : DomainSeq C.toScales e he R} {hn : n ≤ C.k}, (∀ j, n < j → D.toSeqDom.Ω j = ∅) →
    27 ≤ R → (20 + 2 * (200 * R₀.L)) * R₀.L * R₀.L ^ W.w * R₀.L ≤ R₀.L ^ e →
    2 * C.L ≤ R * C.L ^ e → ∀ (hw : W.w ≤ e) {E : ParameterFamilies (D.reblock W.w hw).toSeqDom hG C.eM n κ},
      W.IsSupplied γ E →
    ∀ {Wp : Finset (Site C.size)}, D.HasCollar Wp → E.ΩD ⊆ C.toTorus Wp →
      IsWalkSupport D.toSeqDom n W.w (200 * R₀.L + 1) E.ΩD (D.toSeqDom.ef ⁻¹' C.toTorus Wp) →
    ∀ {U : GField G C.size} {α : ℝ}, 0 ≤ α → α ≤ c →
      RetainedBaseFieldBounds (S := D.toSeqDom) hG (D.toSeqDom.ef ⁻¹' C.toTorus Wp)
        (U.toConfig.cast D.size_eq_N0) α →
    ∀ {U' : Config N C.size}, (∀ μ x, U' μ x ∈ G.complexified) →
      (∀ b ∈ bondsIn Wp, U' b.1 b.2 = U.toConfig b.1 b.2) →
    ∀ {A₀ : Finset (C.pi n hn).Idx} {s : (C.pi n hn).Idx → ℂ}, (∀ i ∉ A₀, s i = 1) →
    ∀ {C' : Form1 N (SequenceAverages.N0 D.toSeqDom) →
          retainedLayerBonds D.toSeqDom E.ΩD → Mat}
      {F : Form1 N (SequenceAverages.N0 D.toSeqDom) →
        Form1 N (SequenceAverages.N0 D.toSeqDom) → Form1 N (SequenceAverages.N0 D.toSeqDom)},
      IsFixedPointPair (S := D.toSeqDom) hG E.ΩD (U.toConfig.cast D.size_eq_N0)
        (current (aC D.toSeqDom) hG (U.toConfig.cast D.size_eq_N0)) a C' F →
    ∀ {𝔧 : Form1 N C.size} {𝔟 𝔟₁ : LBond D.toSeqDom → Mat} {ρ : ℝ}, 0 ≤ ρ → ρ ≤ c →
      (∀ c ∈ retainedLayerBonds D.toSeqDom (C.toTorus Wp), 𝔟 c ∈ G.lieC ∧ c.ac * ‖𝔟 c‖ ≤ ρ) →
      (∀ c ∈ retainedLayerBonds D.toSeqDom E.ΩD, 𝔟₁ c = 𝔟 c) →
      landauFieldNorm (U.toConfig.cast D.size_eq_N0) (fun _ ↦ 1)
        (retainedSecondProjectedGreen (S := D.toSeqDom) hG E.ΩD (U.toConfig.cast D.size_eq_N0)
          (current (aC D.toSeqDom) hG (U.toConfig.cast D.size_eq_N0))
          (Form1.cast D.size_eq_N0 𝔧)) ≤ ρ →
      Form1.cast D.size_eq_N0 ((D.reblock W.w hw).paramCubeSourceField E A₀ s
          (PairFrame.ofPair U' (current (C.spacing 0 : ℂ) hG U')) 𝔧 𝔟) =
        retainedNestedDirichletSolution (S := D.toSeqDom) hG E.ΩD (U.toConfig.cast D.size_eq_N0)
          (current (aC D.toSeqDom) hG (U.toConfig.cast D.size_eq_N0)) C' F 𝔟₁
          (retainedSecondProjectedGreen (S := D.toSeqDom) hG E.ΩD (U.toConfig.cast D.size_eq_N0)
            (current (aC D.toSeqDom) hG (U.toConfig.cast D.size_eq_N0))
            (Form1.cast D.size_eq_N0 𝔧)) := by
  obtain ⟨w₀, h₀⟩ := ParameterFamilies.exists_sourceSolution_one_eq hG R₀ hL
  refine ⟨w₀, fun W hW κ γ a hκ hγ ha ↦ ?_⟩
  obtain ⟨c, hc, h⟩ := h₀ W hW hκ hγ ha
  refine ⟨c, hc, ?_⟩
  intro C hCL e R n he _ D hn hΩ hR hb hLR hw E hE Wp hcol hΩW hWs U α hα hαc hUb U' hU' hUU' A₀ s hs C' F hF
    𝔧 𝔟 𝔟₁ ρ hρ hρc h𝔟 h𝔟₁ h𝔧
  classical
  -- the data cut off to the bonds of the layers in `W'`
  obtain ⟨𝔟', h𝔟'⟩ : ∃ 𝔟' : LBond D.toSeqDom → Mat, ∀ c, 𝔟' c =
      if c ∈ retainedLayerBonds D.toSeqDom (C.toTorus Wp) then 𝔟 c else 0 := ⟨_, fun _ ↦ rfl⟩
  have h𝔟'c (c) : 𝔟' c ∈ G.lieC ∧ c.ac * ‖𝔟' c‖ ≤ ρ := by
    rw [h𝔟']
    split_ifs with hcW
    · exact h𝔟 c hcW
    · exact ⟨(G.lieCSubmodule hG).zero_mem, by rwa [norm_zero, mul_zero]⟩
  have hJ : Form1.cast D.size_eq_N0 (current (C.spacing 0 : ℂ) hG U') =
      current (aC D.toSeqDom) hG (U'.cast D.size_eq_N0) := by
    rw [form1_cast_current, aC, D.a0_toSeqDom]
  have key := h hΩ hCL hn hR hb hw (retained_base_cells hw) hE hWs
    ((LatticeKappa.isGField_cast _).2 U.isGField_toConfig) hα hαc hUb
    (U' := U'.cast D.size_eq_N0)
    (fun μ x ↦ by rw [Config.cast_apply_eq]; exact hU' μ _)
    (fun μ x hx hx' ↦ by
      rw [D.ef_preimage_toTorus, Site.mem_image_cast, mem_coe] at hx hx'
      rw [Site.cast_add, Site.cast_unit] at hx'
      rw [Config.cast_apply_eq, Config.cast_apply_eq]
      exact hUU' (μ, _) (mem_bondsIn.2 ⟨hx, hx'⟩))
    ((D.reblock W.w hw).torusCubes_parameterCubes_eq (A₀ := A₀) (s := s) fun i hi ↦ by
      rw [hs i hi]; exact one_ne_zero) hF (fun c ↦ (h𝔟'c c).1) hρ hρc (fun c ↦ (h𝔟'c c).2) h𝔧
  have hq : (PairFrame.ofPair U' (current (C.spacing 0 : ℂ) hG U')).toQuad
      (D.reblock W.w hw) = Quad.ofPair (S := (D.reblock W.w hw).toSeqDom)
        (U'.cast D.size_eq_N0) (current (aC D.toSeqDom) hG (U'.cast D.size_eq_N0)) :=
    congrArg (Quad.ofPair (S := (D.reblock W.w hw).toSeqDom) _) hJ
  have hs' : ∀ c ∈ (D.reblock W.w hw).torusCubes (CubeSystem.parameterCubes A₀ s),
      (D.reblock W.w hw).torusParameters s c = 1 :=
    fun c hc ↦ hs _ (gridIndex_notMem_of_mem_torusCubes hc)
  -- the rows which the families read are bonds of the layers in `W'`
  have hread (c : LBond D.toSeqDom) (hc : c.1.2.1 ∈ ZSigma E.hD C.eM n
      ((D.reblock W.w hw).torusRegion A₀)
      ((D.reblock W.w hw).torusCubes (CubeSystem.parameterCubes A₀ s))) :
      c ∈ retainedLayerBonds D.toSeqDom (C.toTorus Wp) := by
    obtain ⟨x, h₁, hxc, h₂⟩ :=
      ParameterFamilies.exists_mem_of_mem_ZSigma hΩ hw (retained_base_cells hw) hWs hc
    by_cases h0 : c.scale = 0
    · have h₃ : D.toSeqDom.bend 0 (D.toSeqDom.ef x) c.1.2.2 ∈ C.toTorus Wp :=
        (SFBounds.ef_add_unit (S := D.toSeqDom) x c.1.2.2) ▸ h₂ c.1.2.2
      refine ⟨hxc ▸ h₁, ?_⟩
      rw [h0, ← hxc]
      exact h₃
    · refine DomainSeq.mem_retainedLayerBonds_toTorus_iff.2 ?_
      have hcell := hcol.bondCells_subset hLR c.2.1 (Nat.one_le_iff_ne_zero.2 h0) le_rfl
        (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1
          (D.mem_layerBonds_lbondSite c)).1)
      exact Scales.mem_bondsWithin.2 ⟨hcell (C.centre_mem_bondCells_left _ _),
        hcell (C.centre_mem_bondCells_right _ _)⟩
  refine Eq.trans ?_ (key.trans ?_)
  swap
  · refine retainedNestedDirichletSolution_congr_rows (S := D.toSeqDom) hG fun c hc ↦ ?_
    rw [h𝔟₁ c hc, h𝔟', ite_eq_left]
    exact ⟨hΩW hc.1, hΩW hc.2⟩
  refine Eq.trans (?_ : _ = E.framedSourceSolution ((D.reblock W.w hw).torusRegion A₀)
    ((D.reblock W.w hw).torusCubes (CubeSystem.parameterCubes A₀ s))
    ((D.reblock W.w hw).torusParameters s)
    ((PairFrame.ofPair U' (current (C.spacing 0 : ℂ) hG U')).toQuad (D.reblock W.w hw)) 1 (Form1.cast D.size_eq_N0 𝔧) 𝔟) ?_
  · exact (Form1.cast_cast _ _ _).trans (Form1.cast_rfl _)
  refine ParameterFamilies.framedSourceSolution_one.trans ?_
  rw [hq]
  refine (ParameterFamilies.sourceSolution_congr_param hs').trans (congrArg Subtype.val
    (ParameterFamilies.sourceSolution_congr_data fun c hc ↦ ?_))
  exact (h𝔟' c).symm ▸ (ite_eq_left (hread c hc)).symm

end DomainSeq

end CoreLean.WilsonLoop

end
