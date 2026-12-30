module

public import CoreLean.WilsonLoop.Core.ChainSecondEntry
public import CoreLean.WilsonLoop.Core.ParameterFieldComponents

/-!
# The fields on a separated set of cubes of `π_n`

A set `K` of cubes of a field which shares no wall with its other cubes: on `K` the fields
`𝓗°(s; 𝔟)` and `𝓗_𝔧(s; 𝔟)` are those formed with the cubes of `K` alone, with the empty centre and
the parameters one on the cubes of the centre (Core `prop:parameter-field`(iv)).  So two fields with
different centres, other cubes and frames agree on `K`, if they have there one pair, the same
parameters, the same data and the same source.

## Main definitions

* `CubeSystem.componentParameters`: the parameters on `K` with the value one on the centre.

## Main statements

* `DomainSeq.paramCubeField_apply_eq_of_separated`,
  `DomainSeq.paramCubeSourceField_apply_eq_of_separated`: the fields on `K`.
* `DomainSeq.paramCubeField_apply_eq_on_common`, `DomainSeq.paramCubeSourceField_apply_eq_on_common`:
  two fields with different centres, cubes, and frames on a common set `K`.
* `DomainSeq.paramCubeField_apply_eq_on_subdomain`,
  `DomainSeq.paramCubeSourceField_apply_eq_on_subdomain`: the fields on a domain and on a larger one.

## References

* Core `prop:parameter-field`(iv), (vii), `def:chain-fields`, `lem:term-pieces`(i).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k}

/-- **The parameters of a set `K` of cubes of a field**: those of the field, with the value one on
the cubes of the centre `A₀`, and zero off `K`. -/
def CubeSystem.componentParameters (A₀ K : Finset (C.pi n hn).Idx) (s : (C.pi n hn).Idx → ℂ) :
    (C.pi n hn).Idx → ℂ :=
  fun i ↦ if i ∈ K then if i ∈ A₀ then 1 else s i else 0

variable {A₀ B K : Finset (C.pi n hn).Idx} {s : (C.pi n hn).Idx → ℂ}

/-- The cubes of the field which is formed with `K` are the cubes of `K`. -/
theorem CubeSystem.parameterCubes_componentParameters (hK : K ⊆ CubeSystem.fieldCubes A₀ s) :
    CubeSystem.parameterCubes ∅ (CubeSystem.componentParameters A₀ K s) = K := by
  ext i
  rw [CubeSystem.mem_parameterCubes, CubeSystem.componentParameters]
  refine ⟨fun h ↦ by_contra fun hi ↦ h.2 (ite_eq_right hi), fun hi ↦ ⟨notMem_empty i, ?_⟩⟩
  rw [ite_eq_left hi]
  split_ifs with h
  · exact one_ne_zero
  · exact (CubeSystem.mem_parameterCubes.1 ((mem_union.1 (hK hi)).resolve_left h)).2

namespace DomainSeq

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {e R : ℕ}
  {he : e ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e he R} {κ : ℝ}
  {E : ParameterFamilies D.toSeqDom hG C.eM n κ} {F : PairFrame N C.size}
  {𝔧 : Form1 N C.size} {𝔟 : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

private theorem torusRegion_empty : D.torusRegion (∅ : Finset (C.pi n hn).Idx) = ∅ := by
  rw [torusRegion]
  simp [CubeGrid.unionSites]
  rfl

private theorem torusRegion_eq_cellsUnion :
    D.torusRegion A₀ = ParameterFamilies.cellsUnion D.toSeqDom C.eM n (D.torusCubes A₀) := by
  rw [ParameterFamilies.cellsUnion, piSide_eq_sp, torusRegion,
    show C.toTorus ((C.pi n hn).unionSites A₀) = _ from
      C.toTorus_unionSites (CubeSystem.le_of_le_k hn le_rfl : C.eM + n ≤ C.mT + C.k) A₀]
  exact Eq.symm (set_biUnion_finset_image (s := A₀) (f := fun i ↦ C.emb ((C.pi n hn).centre i))
    (g := fun c ↦ cell (sp D.toSeqDom.L D.toSeqDom.k (C.eM + n)) c))

private theorem coe_torusCubes_subset : (D.torusCubes A₀ : Set (Tor (ellT D.toSeqDom.L
    D.toSeqDom.mT))) ⊆ WalkFamilies.paramCubes (S := D.toSeqDom) C.eM n ∅ := by
  rw [WalkFamilies.paramCubes_empty]
  intro c hc
  obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hc)
  exact (C.mem_lat_iff_exists_centre (CubeSystem.le_of_le_k hn le_rfl)).2 ⟨i, rfl⟩

private theorem gridIndex_centre (i : (C.pi n hn).Idx) :
    Scales.gridIndex (CubeSystem.le_of_le_k hn le_rfl : C.eM + n ≤ C.mT + C.k)
      (C.emb ((C.pi n hn).centre i)) = i :=
  Scales.gridIndex_emb_centre (S := C.toScales) _ i

/-- The hypotheses of the statements on the torus for a set `K` of cubes which shares no wall with
the other cubes of the field. -/
private theorem separated_hyps (hK : K ⊆ CubeSystem.fieldCubes A₀ s)
    (hsep : ∀ i ∈ K, ∀ j ∈ CubeSystem.fieldCubes A₀ s,
      (wallGraph (ZMod (C.pi n hn).num)).Adj i j → j ∈ K) :
    (∀ c ∈ D.torusCubes A₀, D.torusParameters (fun i ↦ if i ∈ A₀ then 1 else s i) c = 1) ∧
      (∀ c ∈ D.torusCubes (CubeSystem.parameterCubes A₀ s),
        D.torusParameters s c = D.torusParameters (fun i ↦ if i ∈ A₀ then 1 else s i) c) ∧
      D.torusCubes K ⊆ D.torusCubes A₀ ∪ D.torusCubes (CubeSystem.parameterCubes A₀ s) ∧
      (∀ c ∈ D.torusCubes K, ∀ d, StepIn (ellT D.toSeqDom.L D.toSeqDom.mT)
        (piSide (S := D.toSeqDom) C.eM n)
        ((D.torusCubes A₀ ∪ D.torusCubes (CubeSystem.parameterCubes A₀ s) :
          Finset (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))) : Set _) c d → d ∈ D.torusCubes K) ∧
      ∀ c ∈ D.torusCubes K, D.torusParameters (fun i ↦ if i ∈ A₀ then 1 else s i) c =
        D.torusParameters (CubeSystem.componentParameters A₀ K s) c := by
  have hU : D.torusCubes A₀ ∪ D.torusCubes (CubeSystem.parameterCubes A₀ s) =
      D.torusCubes (CubeSystem.fieldCubes A₀ s) := (image_union _ _).symm
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_, hU ▸ image_subset_image hK, fun c hc d hcd ↦ ?_,
    fun c hc ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hc
    exact (congrArg (fun j ↦ if j ∈ A₀ then (1 : ℂ) else s j) (gridIndex_centre i)).trans
      (ite_eq_left hi)
  · have h := gridIndex_notMem_of_mem_torusCubes hc
    exact (ite_eq_right h).symm
  · rw [hU, piSide_eq_sp] at hcd
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hc
    obtain ⟨j, hj, rfl⟩ := mem_image.1 (mem_coe.1 hcd.2.1)
    have h := Scales.gridIndex_stepIn (S := C.toScales)
      (he := (CubeSystem.le_of_le_k hn le_rfl : C.eM + n ≤ C.mT + C.k)) (fun c hc ↦ by
        have := coe_torusCubes_subset hc
        rwa [WalkFamilies.paramCubes_empty] at this) hcd
    rw [gridIndex_centre, gridIndex_centre] at h
    refine mem_image_of_mem _ ?_
    rcases h with rfl | h
    · exact hi
    · exact hsep i hi j hj h
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hc
    refine (congrArg (fun j ↦ if j ∈ A₀ then (1 : ℂ) else s j) (gridIndex_centre i)).trans ?_
    exact ((congrArg (CubeSystem.componentParameters A₀ K s) (gridIndex_centre i)).trans
      (ite_eq_left hi)).symm

/-- The parameters and the frame of a field are those of the field which is formed with `K`. -/
theorem IsCubeFieldDefined.component (hκ : 0 < κ) (h : D.IsCubeFieldDefined E A₀ s F B)
    (hK : K ⊆ CubeSystem.fieldCubes A₀ s) :
    D.IsCubeFieldDefined E ∅ (CubeSystem.componentParameters A₀ K s) F K where
  parameters := by
    refine ⟨fun i hi _ ↦ ite_eq_right hi, fun i _ ↦ ?_⟩
    unfold CubeSystem.componentParameters
    split_ifs with hi hi₀
    · rw [norm_one]
      exact Real.one_lt_exp_iff.2 hκ
    · exact h.parameters.norm_lt i hi₀
    · rw [norm_zero]
      exact Real.exp_pos _
  K_mem := h.K_mem
  ψ_mem := h.ψ_mem
  p_mem := h.p_mem
  skew := h.skew
  adm := h.adm.mono fun x hx ↦ by
    rw [CubeSystem.fieldCubes, CubeSystem.parameterCubes_componentParameters hK, empty_union] at hx
    exact CubeGrid.unionSites_mono hK hx

private theorem mem_region_of_mem {x : Site C.size} (hx : x ∈ (C.pi n hn).unionSites K) :
    D.toSeqDom.ef (x.cast D.size_eq_N0) ∈
      ParameterFamilies.region D.toSeqDom C.eM n ∅ (D.torusCubes K) := by
  rw [ParameterFamilies.region_empty, ← torusRegion_eq_cellsUnion, D.ef_mem_torusRegion]
  simpa using hx

/-- **The field `𝓗°(s; 𝔟)` on a set `K` of its cubes which shares no wall with the others** (Core
`prop:parameter-field`(iv), `def:chain-fields`): it is the field formed with the cubes of `K` alone,
with the empty centre and the parameters one on the cubes of the centre, and the data are small for
this field too. -/
theorem paramCubeField_apply_eq_of_separated (hκ : 0 < κ) (h : D.IsCubeFieldDefined E A₀ s F B)
    (hK : K ⊆ CubeSystem.fieldCubes A₀ s)
    (hsep : ∀ i ∈ K, ∀ j ∈ CubeSystem.fieldCubes A₀ s,
      (wallGraph (ZMod (C.pi n hn).num)).Adj i j → j ∈ K) {a : ℝ} (ha : 1 ≤ a)
    (h𝔟 : D.IsSmallCubeData E A₀ s F a 𝔟) :
    D.IsSmallCubeData E ∅ (CubeSystem.componentParameters A₀ K s) F a 𝔟 ∧
      ∀ x ∈ (C.pi n hn).unionSites K, ∀ μ, D.paramCubeField E A₀ s F 𝔟 μ x =
        D.paramCubeField E ∅ (CubeSystem.componentParameters A₀ K s) F 𝔟 μ x := by
  obtain ⟨h1, hss, hKσ, hst, hKs⟩ := separated_hyps (D := D) hK hsep
  obtain ⟨hsm, heq⟩ := ParameterFamilies.field_apply_eq_of_separated hκ torusRegion_eq_cellsUnion
    coe_torusCubes_subset h1 hss h.isDefinedAt hKσ hst ha h𝔟
  constructor
  · rw [IsSmallCubeData, torusRegion_empty, CubeSystem.parameterCubes_componentParameters hK]
    exact hsm
  · intro x hx μ
    rw [paramCubeField, paramCubeField, Form1.cast_apply_eq, Form1.cast_apply_eq,
      torusRegion_empty, CubeSystem.parameterCubes_componentParameters hK]
    refine congrArg (Ad _) ((heq _ (mem_region_of_mem hx) μ).trans ?_)
    simp only [ParameterFamilies.field, ParameterFamilies.solution,
      ParameterFamilies.sourceSolution_congr_parameters hKs]

/-- **The function `𝓗_𝔧(s; 𝔟)` with a source on a set `K` of its cubes which shares no wall with the
others** (Core `prop:parameter-field`(iv), (vii), `def:chain-fields`): it is the function formed with
the cubes of `K` alone, with the empty centre and the parameters one on the cubes of the centre, and
the data and the source are small for this function too. -/
theorem paramCubeSourceField_apply_eq_of_separated (hκ : 0 < κ)
    (h : D.IsCubeFieldDefined E A₀ s F B) (hK : K ⊆ CubeSystem.fieldCubes A₀ s)
    (hsep : ∀ i ∈ K, ∀ j ∈ CubeSystem.fieldCubes A₀ s,
      (wallGraph (ZMod (C.pi n hn).num)).Adj i j → j ∈ K) {a : ℝ} (ha : 1 ≤ a)
    (h𝔟 : D.IsSmallCubeSource E A₀ s F a 𝔧 𝔟) :
    D.IsSmallCubeSource E ∅ (CubeSystem.componentParameters A₀ K s) F a 𝔧 𝔟 ∧
      ∀ x ∈ (C.pi n hn).unionSites K, ∀ μ, D.paramCubeSourceField E A₀ s F 𝔧 𝔟 μ x =
        D.paramCubeSourceField E ∅ (CubeSystem.componentParameters A₀ K s) F 𝔧 𝔟 μ x := by
  obtain ⟨h1, hss, hKσ, hst, hKs⟩ := separated_hyps (D := D) hK hsep
  obtain ⟨hsm, heq⟩ := ParameterFamilies.sourceSolution_apply_eq_of_separated hκ
    torusRegion_eq_cellsUnion coe_torusCubes_subset h1 hss h.isDefinedAt hKσ hst ha h𝔟
  constructor
  · rw [IsSmallCubeSource, torusRegion_empty, CubeSystem.parameterCubes_componentParameters hK]
    refine ⟨hsm.mem, ?_⟩
    have hf := hsm.le
    simp only [ParameterFamilies.force, ParameterFamilies.operators,
      ParameterFamilies.extendParam_congr hKs] at hf
    exact hf
  · intro x hx μ
    rw [paramCubeSourceField, paramCubeSourceField, Form1.cast_apply_eq, Form1.cast_apply_eq,
      torusRegion_empty, CubeSystem.parameterCubes_componentParameters hK]
    refine congrArg (Ad _) ((heq _ (mem_region_of_mem hx) μ).trans ?_)
    rw [ParameterFamilies.sourceSolution_congr_parameters hKs]

/-! ### Two fields with a common separated set of cubes -/

variable {A₀' B' : Finset (C.pi n hn).Idx} {s' : (C.pi n hn).Idx → ℂ} {F' : PairFrame N C.size}
  {𝔧' : Form1 N C.size} {𝔟' : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

omit [NeZero N] in
private theorem fieldCubes_component (hK : K ⊆ CubeSystem.fieldCubes A₀ s) :
    CubeSystem.fieldCubes ∅ (CubeSystem.componentParameters A₀ K s) = K := by
  rw [CubeSystem.fieldCubes, CubeSystem.parameterCubes_componentParameters hK, empty_union]

/-- **Two fields `𝓗°(s; 𝔟)` agree on a common set `K` of cubes which shares no wall with the other
cubes of either field** (Core `prop:parameter-field`(iv), (vi), `lem:second-entry`(i)), if on `K` the
parameters agree, where the cubes of the centres have the parameter one, and the frames have one
pair there, and the data agree there.  The centres, the frames and the other cubes may differ. -/
theorem paramCubeField_apply_eq_on_common [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hκ : 0 < κ) (hE : E.IsPairFunction) (h : D.IsCubeFieldDefined E A₀ s F B)
    (h' : D.IsCubeFieldDefined E A₀' s' F' B') (hK : K ⊆ CubeSystem.fieldCubes A₀ s)
    (hK' : K ⊆ CubeSystem.fieldCubes A₀' s')
    (hsep : ∀ i ∈ K, ∀ j ∈ CubeSystem.fieldCubes A₀ s,
      (wallGraph (ZMod (C.pi n hn).num)).Adj i j → j ∈ K)
    (hsep' : ∀ i ∈ K, ∀ j ∈ CubeSystem.fieldCubes A₀' s',
      (wallGraph (ZMod (C.pi n hn).num)).Adj i j → j ∈ K)
    (hs : CubeSystem.componentParameters A₀ K s = CubeSystem.componentParameters A₀' K s')
    (hF : PairFrame.SamePairOn G (C.spacing 0 : ℂ) ((C.pi n hn).unionSites K) F F')
    (hU : ∀ b ∈ bondsIn ((C.pi n hn).unionSites K), F'.config b.1 b.2 ∈ G.complexified)
    (hbb : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites K → 𝔟 c = 𝔟' c)
    (h𝔟 : D.IsSmallCubeData E A₀ s F 16 𝔟) (h𝔟' : D.IsSmallCubeData E A₀' s' F' 1 𝔟')
    {x : Site C.size} (hx : x ∈ (C.pi n hn).unionSites K) (μ : Fin 4) :
    D.paramCubeField E A₀ s F 𝔟 μ x = D.paramCubeField E A₀' s' F' 𝔟' μ x := by
  obtain ⟨hsm, heq⟩ := paramCubeField_apply_eq_of_separated hκ h hK hsep (by norm_num) h𝔟
  obtain ⟨hsm', heq'⟩ := paramCubeField_apply_eq_of_separated hκ h' hK' hsep' le_rfl h𝔟'
  rw [heq x hx μ, heq' x hx μ]
  have hc := fieldCubes_component hK
  refine congrFun₂ (paramCubeField_eq_of_samePairOn hE (h.component hκ hK) (h'.component hκ hK')
    (fun i _ ↦ congrFun hs i) ?_ ?_ ?_ hsm hsm') μ x <;> rw [hc]
  exacts [hF, hU, hbb]

/-- **Two functions `𝓗_𝔧(s; 𝔟)` with sources agree on a common set `K` of cubes which shares no wall
with the other cubes of either function** (Core `prop:parameter-field`(iv), (vi), (vii),
`lem:second-entry`(i)), if on `K` the parameters agree, where the cubes of the centres have the
parameter one, and the frames have one pair there, and the data and the sources agree there. -/
theorem paramCubeSourceField_apply_eq_on_common [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hκ : 0 < κ) (hE : E.IsPairFunction)
    (h : D.IsCubeFieldDefined E A₀ s F B) (h' : D.IsCubeFieldDefined E A₀' s' F' B')
    (hK : K ⊆ CubeSystem.fieldCubes A₀ s) (hK' : K ⊆ CubeSystem.fieldCubes A₀' s')
    (hsep : ∀ i ∈ K, ∀ j ∈ CubeSystem.fieldCubes A₀ s,
      (wallGraph (ZMod (C.pi n hn).num)).Adj i j → j ∈ K)
    (hsep' : ∀ i ∈ K, ∀ j ∈ CubeSystem.fieldCubes A₀' s',
      (wallGraph (ZMod (C.pi n hn).num)).Adj i j → j ∈ K)
    (hs : CubeSystem.componentParameters A₀ K s = CubeSystem.componentParameters A₀' K s')
    (hF : PairFrame.SamePairOn G (C.spacing 0 : ℂ) ((C.pi n hn).unionSites K) F F')
    (hU : ∀ b ∈ bondsIn ((C.pi n hn).unionSites K), F'.config b.1 b.2 ∈ G.complexified)
    (hj : ∀ μ, ∀ x ∈ (C.pi n hn).unionSites K, 𝔧 μ x = 𝔧' μ x)
    (hbb : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites K → 𝔟 c = 𝔟' c)
    (h𝔟 : D.IsSmallCubeSource E A₀ s F 16 𝔧 𝔟) (h𝔟' : D.IsSmallCubeSource E A₀' s' F' 1 𝔧' 𝔟')
    {x : Site C.size} (hx : x ∈ (C.pi n hn).unionSites K) (μ : Fin 4) :
    D.paramCubeSourceField E A₀ s F 𝔧 𝔟 μ x = D.paramCubeSourceField E A₀' s' F' 𝔧' 𝔟' μ x := by
  obtain ⟨hsm, heq⟩ := paramCubeSourceField_apply_eq_of_separated hκ h hK hsep (by norm_num) h𝔟
  obtain ⟨hsm', heq'⟩ := paramCubeSourceField_apply_eq_of_separated hκ h' hK' hsep' le_rfl h𝔟'
  rw [heq x hx μ, heq' x hx μ]
  have hc := fieldCubes_component hK
  refine congrFun₂ (paramCubeSourceField_eq_of_samePairOn hE (h.component hκ hK)
    (h'.component hκ hK') (fun i _ ↦ congrFun hs i) ?_ ?_ ?_ ?_ hsm hsm') μ x <;> rw [hc]
  exacts [hF, hU, hj, hbb]

/-! ### The fields on two domains -/

/-- The cubes of a field with the centre `Y ∩ M` and with its parameters in `Y`, and those of a
field on a larger domain with the same parameters on `Y`. -/
private theorem fieldCubes_subdomain {Y Y' M : Finset (C.pi n hn).Idx} (hYY' : Y ⊆ Y')
    (hY : CubeSystem.fieldCubes (Y ∩ M) s ⊆ Y) (hs : ∀ i ∈ Y, i ∉ M → s i = s' i) :
    CubeSystem.fieldCubes (Y ∩ M) s ⊆ CubeSystem.fieldCubes (Y' ∩ M) s' ∧
      CubeSystem.fieldCubes (Y' ∩ M) s' ∩ Y ⊆ CubeSystem.fieldCubes (Y ∩ M) s ∧
      CubeSystem.componentParameters (Y ∩ M) (CubeSystem.fieldCubes (Y ∩ M) s) s =
        CubeSystem.componentParameters (Y' ∩ M) (CubeSystem.fieldCubes (Y ∩ M) s) s' := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, funext fun i ↦ ?_⟩
  · have hiY := hY hi
    by_cases hM : i ∈ M
    · exact mem_union_left _ (mem_inter.2 ⟨hYY' hiY, hM⟩)
    · have h := (CubeSystem.mem_parameterCubes.1
        ((mem_union.1 hi).resolve_left fun h ↦ hM (mem_inter.1 h).2)).2
      exact mem_union_right _ (CubeSystem.mem_parameterCubes.2
        ⟨fun h ↦ hM (mem_inter.1 h).2, hs i hiY hM ▸ h⟩)
  · obtain ⟨hi, hiY⟩ := mem_inter.1 hi
    by_cases hM : i ∈ M
    · exact mem_union_left _ (mem_inter.2 ⟨hiY, hM⟩)
    · have h := (CubeSystem.mem_parameterCubes.1
        ((mem_union.1 hi).resolve_left fun h ↦ hM (mem_inter.1 h).2)).2
      exact mem_union_right _ (CubeSystem.mem_parameterCubes.2
        ⟨fun h ↦ hM (mem_inter.1 h).2, (hs i hiY hM).symm ▸ h⟩)
  · unfold CubeSystem.componentParameters
    refine ite_congr rfl (fun hi ↦ ?_) fun _ ↦ rfl
    have hiY := hY hi
    by_cases hM : i ∈ M
    · rw [ite_eq_left (mem_inter.2 ⟨hiY, hM⟩), ite_eq_left (mem_inter.2 ⟨hYY' hiY, hM⟩)]
    · rw [ite_eq_right fun h ↦ hM (mem_inter.1 h).2, ite_eq_right fun h ↦ hM (mem_inter.1 h).2,
        hs i hiY hM]

/-- **The field `𝓗°(s; 𝔟)` on a domain `Y` and on a larger one `Y'`** (Core `lem:term-pieces`(i),
(ii), "by the locality"): the centres are the cubes of one set `M` in the two domains, and the cubes
of the first field lie in `Y⁻`.  If on `Y` the parameters agree off the centre, the frames have one
pair, and the data agree, the two fields agree on `Y`. -/
theorem paramCubeField_apply_eq_on_subdomain [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hκ : 0 < κ) (hE : E.IsPairFunction)
    {Y Y' M : Finset (C.pi n hn).Idx} (hYY' : Y ⊆ Y')
    (h : D.IsCubeFieldDefined E (Y ∩ M) s F B) (h' : D.IsCubeFieldDefined E (Y' ∩ M) s' F' B')
    (hY : CubeSystem.fieldCubes (Y ∩ M) s ⊆ Cubes.shrink 1 Y)
    (hs : ∀ i ∈ Y, i ∉ M → s i = s' i)
    (hF : PairFrame.SamePairOn G (C.spacing 0 : ℂ) ((C.pi n hn).unionSites Y) F F')
    (hU : ∀ b ∈ bondsIn ((C.pi n hn).unionSites Y), F'.config b.1 b.2 ∈ G.complexified)
    (hbb : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites Y → 𝔟 c = 𝔟' c)
    (h𝔟 : D.IsSmallCubeData E (Y ∩ M) s F 16 𝔟)
    (h𝔟' : D.IsSmallCubeData E (Y' ∩ M) s' F' 1 𝔟')
    {x : Site C.size} (hx : x ∈ (C.pi n hn).unionSites Y) (μ : Fin 4) :
    D.paramCubeField E (Y ∩ M) s F 𝔟 μ x = D.paramCubeField E (Y' ∩ M) s' F' 𝔟' μ x := by
  obtain ⟨hsub, hYY, hp⟩ := fieldCubes_subdomain hYY' (hY.trans (Cubes.shrink_subset 1 Y)) hs
  have hKY := CubeGrid.unionSites_mono (g := C.pi n hn) (hY.trans (Cubes.shrink_subset 1 Y))
  by_cases hxK : x ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes (Y ∩ M) s)
  · exact paramCubeField_apply_eq_on_common hκ hE h h' Subset.rfl hsub (fun _ _ _ hj _ ↦ hj)
      (fun i hi j hj hij ↦ hYY (mem_inter.2 ⟨hj, Cubes.mem_shrink.1 (hY hi) j
        (Cubes.touch_of_adj hij)⟩)) hp (hF.mono hKY) (fun b hb ↦ hU b (bondsIn_mono hKY hb))
      (fun c hc ↦ hbb c (hKY hc)) h𝔟 h𝔟' hxK μ
  · rw [paramCubeField_apply_eq_zero hxK, paramCubeField_apply_eq_zero fun hx' ↦ hxK ?_]
    exact CubeGrid.mem_unionSites.2 (hYY (mem_inter.2
      ⟨CubeGrid.mem_unionSites.1 hx', CubeGrid.mem_unionSites.1 hx⟩))

/-- **The function `𝓗_𝔧(s; 𝔟)` with a source on a domain `Y` and on a larger one** (Core
`lem:term-pieces`(i), (ii)): see `paramCubeField_apply_eq_on_subdomain`; the sources agree on `Y`
too. -/
theorem paramCubeSourceField_apply_eq_on_subdomain [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hκ : 0 < κ) (hE : E.IsPairFunction)
    {Y Y' M : Finset (C.pi n hn).Idx} (hYY' : Y ⊆ Y')
    (h : D.IsCubeFieldDefined E (Y ∩ M) s F B) (h' : D.IsCubeFieldDefined E (Y' ∩ M) s' F' B')
    (hY : CubeSystem.fieldCubes (Y ∩ M) s ⊆ Cubes.shrink 1 Y)
    (hs : ∀ i ∈ Y, i ∉ M → s i = s' i)
    (hF : PairFrame.SamePairOn G (C.spacing 0 : ℂ) ((C.pi n hn).unionSites Y) F F')
    (hU : ∀ b ∈ bondsIn ((C.pi n hn).unionSites Y), F'.config b.1 b.2 ∈ G.complexified)
    (hj : ∀ μ, ∀ x ∈ (C.pi n hn).unionSites Y, 𝔧 μ x = 𝔧' μ x)
    (hbb : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites Y → 𝔟 c = 𝔟' c)
    (h𝔟 : D.IsSmallCubeSource E (Y ∩ M) s F 16 𝔧 𝔟)
    (h𝔟' : D.IsSmallCubeSource E (Y' ∩ M) s' F' 1 𝔧' 𝔟')
    {x : Site C.size} (hx : x ∈ (C.pi n hn).unionSites Y) (μ : Fin 4) :
    D.paramCubeSourceField E (Y ∩ M) s F 𝔧 𝔟 μ x = D.paramCubeSourceField E (Y' ∩ M) s' F' 𝔧' 𝔟' μ x := by
  obtain ⟨hsub, hYY, hp⟩ := fieldCubes_subdomain hYY' (hY.trans (Cubes.shrink_subset 1 Y)) hs
  have hKY := CubeGrid.unionSites_mono (g := C.pi n hn) (hY.trans (Cubes.shrink_subset 1 Y))
  by_cases hxK : x ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes (Y ∩ M) s)
  · exact paramCubeSourceField_apply_eq_on_common hκ hE h h' Subset.rfl hsub (fun _ _ _ hj _ ↦ hj)
      (fun i hi j hj hij ↦ hYY (mem_inter.2 ⟨hj, Cubes.mem_shrink.1 (hY hi) j
        (Cubes.touch_of_adj hij)⟩)) hp (hF.mono hKY) (fun b hb ↦ hU b (bondsIn_mono hKY hb))
      (fun μ x hx ↦ hj μ x (hKY hx)) (fun c hc ↦ hbb c (hKY hc)) h𝔟 h𝔟' hxK μ
  · rw [paramCubeSourceField_apply_eq_zero hxK, paramCubeSourceField_apply_eq_zero fun hx' ↦ hxK ?_]
    exact CubeGrid.mem_unionSites.2 (hYY (mem_inter.2
      ⟨CubeGrid.mem_unionSites.1 hx', CubeGrid.mem_unionSites.1 hx⟩))

end DomainSeq

end CoreLean.WilsonLoop

end
