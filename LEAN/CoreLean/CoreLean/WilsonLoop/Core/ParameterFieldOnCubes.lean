module

public import CoreLean.WilsonLoop.Core.LocalisationGrid
public import CoreLean.WilsonLoop.Core.ParameterFamilyFrames

/-!
# The functions with parameters on the cubes of `π_n`

The functions with parameters of a sequence (`Core/ParameterFamilyFields.lean`) read their centre
and their parameters on the torus.  The chain (Core `def:chain-fields`) has parameters on the cubes
of the grid `π_n`, pairs on the bonds of the fine lattice, and three sequences whose fields are
composed.  This file puts the functions of any sequence of domains into these terms: the centre is
a set of cubes, the parameters are a function on the cubes, the pair is given by a frame on the
fine lattice of the scales, and the value is a `1`-form on this lattice.

## Main definitions

* `PairFrame`: a frame of a pair in divergence form, on a lattice: the configuration `W`, the
  entries `(K, ψ, p)` and the gauge transformation `k`.
* `PairFrame.AgreeOn`: two frames of one pair on a set of sites; `PairFrame.FormsAgreeOn`: its part
  on the second entries.
* `CubeSystem.IsCubeParameters`: parameters which live on a set `B` of cubes, `Y⁻`, `Y₃⁻` or `Y₂⁻`
  in the chain.
* `CubeSystem.fieldCubes`: the cubes of the centre and those on which the parameters do not
  vanish.
* `DomainSeq.paramCubeField`: `𝓗°(s; 𝔟)` (Core `eq:chain-field`), formed in a frame.
* `DomainSeq.paramCubeSourceField`: `𝓗_𝔧(s; 𝔟)`, the function with the source `𝔧`, formed in a
  frame.
* `DomainSeq.IsCubeFieldDefined`: the hypotheses of `prop:parameter-field` on the parameters and
  the frame.

## Main statements

* `DomainSeq.paramCubeField_eq`, `DomainSeq.paramCubeSourceField_eq`: the fields depend on the pair
  on the cubes of `fieldCubes` only, and not on its frame.
* `DomainSeq.paramCubeField_apply_eq_zero`, `DomainSeq.paramCubeSourceField_apply_eq_zero`: they
  vanish off these cubes.

## References

* Core `def:chain-fields`, `eq:chain-field`, `def:parameter-operators`(i), (ii),
  `prop:parameter-field`(iii), (iv), (vi), (vii), `def:chain-entries`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceAverages SequenceIndex WalkFamilies

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Frames of pairs in divergence form -/

/-- **A frame of a pair in divergence form** (Core `def:chain-entries`(i), with the pairs of
`prop:parameter-field`): the configuration `W` of the frame, the entries `(K, ψ, p)` of its current
`D^*K + Dψ + p`, and the gauge transformation `k`.  The pair is the transform of `(W, K, ψ, p)` by
`k`.  They are given on the whole lattice and read where the pair is given. -/
structure PairFrame (N m : ℕ) where
  /-- The configuration `W`. -/
  config : Config N m
  /-- The entry `K`, on the plaquettes. -/
  K : Form2 N m
  /-- The entry `ψ`, on the sites. -/
  ψ : Form0 N m
  /-- The entry `p`, on the bonds. -/
  p : Form1 N m
  /-- The gauge transformation `k`. -/
  gauge : Site m → (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace PairFrame

variable {m : ℕ}

/-- **Two frames with one second entry in divergence form on a set of sites**: the transforms of
`K`, `ψ` and `p` agree on the sites, bonds and plaquettes of `X`, and the transition has values in
`Gᶜ` there, with the bound `‖Ad‖ ≤ 16` of `prop:parameter-field`(vi). -/
structure FormsAgreeOn (G : GaugeGroup N) (X : Finset (Site m)) (F F' : PairFrame N m) :
    Prop where
  /-- The transforms of `p` agree on the bonds of `X`. -/
  p : ∀ μ x, x ∈ X → x + unit m μ ∈ X → Ad (F.gauge x) (F.p μ x) = Ad (F'.gauge x) (F'.p μ x)
  /-- The transforms of `ψ` agree on the sites of `X`. -/
  ψ : ∀ x ∈ X, Ad (F.gauge x) (F.ψ x) = Ad (F'.gauge x) (F'.ψ x)
  /-- The transforms of `K` agree on the plaquettes of `X`. -/
  K : ∀ μ ν x, x ∈ X → x + unit m μ ∈ X → x + unit m ν ∈ X → x + unit m μ + unit m ν ∈ X →
    Ad (F.gauge x) (F.K μ ν x) = Ad (F'.gauge x) (F'.K μ ν x)
  /-- The transition has values in `Gᶜ`. -/
  mem_complexified : ∀ x ∈ X, (F'.gauge x)⁻¹ * F.gauge x ∈ G.complexified
  /-- The transition is bounded. -/
  norm_Ad_le : ∀ x ∈ X, ∀ Z : Mat, ‖Ad ((F'.gauge x)⁻¹ * F.gauge x) Z‖ ≤ 16 * ‖Z‖

/-- **Two frames of one pair on a set of sites**: the transforms of the configuration and of the
forms agree on the sites, bonds and plaquettes of `X`, with a transition in `Gᶜ` which is bounded
there. -/
structure AgreeOn (G : GaugeGroup N) (X : Finset (Site m)) (F F' : PairFrame N m) : Prop
    extends FormsAgreeOn G X F F' where
  /-- The configurations of the pairs agree on the bonds of `X`. -/
  config : ∀ μ x, x ∈ X → x + unit m μ ∈ X →
    F.config.gauge F.gauge μ x = F'.config.gauge F'.gauge μ x

variable {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R] (D : DomainSeq S e he R)

/-- The quadruple of a frame on upstream's fine lattice of a sequence. -/
def toQuad (F : PairFrame N S.size) : Quad D.toSeqDom N where
  U := F.config.cast D.size_eq_N0
  K μ ν x := F.K μ ν (x.cast D.size_eq_N0.symm)
  ψ x := F.ψ (x.cast D.size_eq_N0.symm)
  p := Form1.cast D.size_eq_N0 F.p

/-- The gauge transformation of a frame on upstream's fine lattice of a sequence. -/
def toGauge (F : PairFrame N S.size) :
    Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  fun x ↦ F.gauge (x.cast D.size_eq_N0.symm)

end PairFrame

/-! ### The cubes of a field -/

section Cubes

variable {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k}

/-- **The cubes with a parameter** (Core `def:chain-fields`, the set `σ`): those which do not belong
to the centre `A₀` and on which `s` does not vanish.  The values of `s` on the centre are not
read. -/
def CubeSystem.parameterCubes (A₀ : Finset (C.pi n hn).Idx) (s : (C.pi n hn).Idx → ℂ) :
    Finset (C.pi n hn).Idx :=
  univ.filter fun i ↦ i ∉ A₀ ∧ s i ≠ 0

/-- **The cubes of a field with parameters** (Core, after `def:chain-fields`): "the union of `σ` and
of the centre". -/
def CubeSystem.fieldCubes (A₀ : Finset (C.pi n hn).Idx) (s : (C.pi n hn).Idx → ℂ) :
    Finset (C.pi n hn).Idx :=
  A₀ ∪ CubeSystem.parameterCubes A₀ s

variable {A₀ : Finset (C.pi n hn).Idx} {s s' : (C.pi n hn).Idx → ℂ}

@[simp]
theorem CubeSystem.mem_parameterCubes {i : (C.pi n hn).Idx} :
    i ∈ CubeSystem.parameterCubes A₀ s ↔ i ∉ A₀ ∧ s i ≠ 0 := by
  simp [CubeSystem.parameterCubes]

theorem CubeSystem.parameterCubes_congr (h : ∀ i ∉ A₀, s i = s' i) :
    CubeSystem.parameterCubes A₀ s = CubeSystem.parameterCubes A₀ s' := by
  ext i
  simp only [CubeSystem.mem_parameterCubes]
  exact and_congr_right fun hi ↦ by rw [h i hi]

/-- **Parameters which live on the cubes of `B`**, for a field with the centre `A₀` (Core
`def:chain-fields`): off the centre they vanish outside `B` and are bounded by `exp κ`.  In the
chain `B` is `Y⁻`, `Y₃⁻` or `Y₂⁻`, "so that each field is formed from its pair on a set which the
domain of the pair contains with a margin of one cube of `π_n`".  In particular nothing is asked at
the parameters `(1, …, 1)`, which are of this kind only if `A₀ ∪ B` is everything. -/
structure CubeSystem.IsCubeParameters (κ : ℝ) (A₀ B : Finset (C.pi n hn).Idx)
    (s : (C.pi n hn).Idx → ℂ) : Prop where
  /-- The parameters vanish outside `B`. -/
  eq_zero : ∀ i ∉ B, i ∉ A₀ → s i = 0
  /-- The parameters are bounded by `exp κ`. -/
  norm_lt : ∀ i ∉ A₀, ‖s i‖ < Real.exp κ

/-- **The cubes of a field lie in `A₀ ∪ B`**, if its parameters live on the cubes of `B`. -/
theorem CubeSystem.IsCubeParameters.fieldCubes_subset {κ : ℝ} {B : Finset (C.pi n hn).Idx}
    (h : CubeSystem.IsCubeParameters κ A₀ B s) : CubeSystem.fieldCubes A₀ s ⊆ A₀ ∪ B :=
  union_subset_union_right fun i hi ↦ by
    obtain ⟨hi₀, hi⟩ := CubeSystem.mem_parameterCubes.1 hi
    by_contra hB
    exact hi (h.eq_zero i hB hi₀)

variable {e R : ℕ} {he : e ≤ C.mT} [NeZero R] (D : DomainSeq C.toScales e he R)

/-- The union of a set of cubes of `π_n`, on the torus of a sequence. -/
def DomainSeq.torusRegion (A : Finset (C.pi n hn).Idx) :
    Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT)) :=
  C.toTorus ((C.pi n hn).unionSites A)

/-- The centres of a set of cubes of `π_n`, on the torus of a sequence. -/
def DomainSeq.torusCubes (A : Finset (C.pi n hn).Idx) :
    Finset (Tor (ellT D.toSeqDom.L D.toSeqDom.mT)) :=
  A.image fun i ↦ C.emb ((C.pi n hn).centre i)

/-- Parameters on the cubes of `π_n` as parameters at their centres on the torus of a sequence. -/
def DomainSeq.torusParameters (s : (C.pi n hn).Idx → ℂ) :
    Tor (ellT D.toSeqDom.L D.toSeqDom.mT) → ℂ :=
  fun c ↦ s (Scales.gridIndex (CubeSystem.le_of_le_k hn le_rfl : C.eM + n ≤ C.mT + C.k) c)

theorem DomainSeq.ef_mem_torusRegion {A : Finset (C.pi n hn).Idx}
    {x : Site (SequenceAverages.N0 D.toSeqDom)} : D.toSeqDom.ef x ∈ D.torusRegion A ↔
      x.cast D.size_eq_N0.symm ∈ (C.pi n hn).unionSites A := by
  rw [D.ef_eq_emb]
  exact Scales.emb_mem_toTorus

/-- The cubes with a parameter are cells of parameters for the centre (Core
`def:parameter-operators`(i)). -/
theorem DomainSeq.torusCubes_subset_paramCubes :
    (D.torusCubes (CubeSystem.parameterCubes A₀ s) : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))) ⊆
      paramCubes (S := D.toSeqDom) C.eM n (D.torusRegion A₀) := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_coe.1 hc)
  have hs := piSide_eq_sp (T := D.toSeqDom) C.eM n
  refine ⟨hs ▸ (C.mem_lat_iff_exists_centre (CubeSystem.le_of_le_k hn le_rfl)).2 ⟨i, rfl⟩, ?_⟩
  intro h
  have h' := Scales.emb_mem_toTorus.1 (h (show C.emb ((C.pi n hn).centre i) ∈ cell _ _ by
    rw [hs]
    exact RetainedGauge.cell_self D.toSeqDom (C.eM + n) _))
  rw [CubeGrid.mem_unionSites, CubeGrid.cubeOf_centre] at h'
  exact (CubeSystem.mem_parameterCubes.1 hi).1 h'

/-- **The set `Y(σ)` of a field is the union of its cubes.** -/
theorem DomainSeq.torusRegion_fieldCubes : D.torusRegion (CubeSystem.fieldCubes A₀ s) =
    D.torusRegion A₀ ∪ ⋃ c ∈ (D.torusCubes (CubeSystem.parameterCubes A₀ s) :
      Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))), cell (piSide (S := D.toSeqDom) C.eM n) c := by
  have hU (A : Finset (C.pi n hn).Idx) : D.torusRegion A =
      ⋃ i ∈ A, cell (piSide (S := D.toSeqDom) C.eM n) (C.emb ((C.pi n hn).centre i)) := by
    rw [piSide_eq_sp]
    exact C.toTorus_unionSites (CubeSystem.le_of_le_k hn le_rfl : C.eM + n ≤ C.mT + C.k) A
  rw [hU, hU, CubeSystem.fieldCubes, set_biUnion_union]
  exact congrArg _ (Eq.symm (set_biUnion_finset_image (s := CubeSystem.parameterCubes A₀ s)
    (f := fun i ↦ C.emb ((C.pi n hn).centre i))
    (g := fun c ↦ cell (piSide (S := D.toSeqDom) C.eM n) c)))

end Cubes

/-! ### The fields -/

namespace DomainSeq

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {C : CubeSystem} {e R n : ℕ}
  {he : e ≤ C.mT} [NeZero R] (D : DomainSeq C.toScales e he R) {hn : n ≤ C.k} {κ : ℝ}

section Defs

variable (E : ParameterFamilies D.toSeqDom hG C.eM n κ) (A₀ : Finset (C.pi n hn).Idx)
  (s : (C.pi n hn).Idx → ℂ) (F : PairFrame N C.size)

/-- **The field `𝓗°(s; 𝔟)` on the cubes of `π_n`** (Core `eq:chain-field`, `def:chain-fields`), as a
`1`-form on the fine lattice: the function of the fluctuation with parameters of the sequence `D`,
less its value at `𝔟 = 0`, with the centre `A₀` and the parameters `s`, at the pair of the frame
`F`, and formed in this frame. -/
def paramCubeField (𝔟 : LBond D.toSeqDom → Mat) : Form1 N C.size :=
  Form1.cast D.size_eq_N0.symm (E.framedField (D.torusRegion A₀)
    (D.torusCubes (CubeSystem.parameterCubes A₀ s))
    (D.torusParameters s) (F.toQuad D) (F.toGauge D) 𝔟)

/-- **The function `𝓗_𝔧(s; 𝔟)` with the source `𝔧` on the cubes of `π_n`** (Core
`def:chain-fields`, the third field), as a `1`-form on the fine lattice: no value is subtracted. -/
def paramCubeSourceField (𝔧 : Form1 N C.size) (𝔟 : LBond D.toSeqDom → Mat) : Form1 N C.size :=
  Form1.cast D.size_eq_N0.symm (E.framedSourceSolution (D.torusRegion A₀)
    (D.torusCubes (CubeSystem.parameterCubes A₀ s))
    (D.torusParameters s) (F.toQuad D) (F.toGauge D)
    (Form1.cast D.size_eq_N0 𝔧) 𝔟)

/-- **The parameters and the frame are those of Core `prop:parameter-field`**, for parameters which
live on the cubes of `B`: `|s| < exp κ` off the centre, the entries of the frame have values in
`𝔤ᶜ`, and the quadruple of the frame is admissible on the cubes of the field.

* **The admissibility** `adm` is a hypothesis on the frames of the chain.  For the first field,
  whose frame is the argument `(𝐔, 𝐉)` itself, it is `lem:argument-admissible`(i) with `Y^♯ = Y⁻`;
  for the second and the third it is `lem:frame-admissible` and `lem:glued-admissible`.
* **The values off the cubes.**  The conditions on the values of `K`, `ψ` and `p` are on the whole
  lattice, but the field reads the frame on its cubes only (`DomainSeq.paramCubeField_eq`).  A frame
  which is given on a domain is extended off it by any entries of this kind, for example by zero. -/
structure IsCubeFieldDefined (B : Finset (C.pi n hn).Idx) : Prop where
  /-- The parameters live on the cubes of `B`, and are bounded by `exp κ`. -/
  parameters : CubeSystem.IsCubeParameters κ A₀ B s
  /-- The entry `K` has values in `𝔤ᶜ`. -/
  K_mem : ∀ μ ν x, F.K μ ν x ∈ G.lieC
  /-- The entry `ψ` has values in `𝔤ᶜ`. -/
  ψ_mem : ∀ x, F.ψ x ∈ G.lieC
  /-- The entry `p` has values in `𝔤ᶜ`. -/
  p_mem : ∀ μ x, F.p μ x ∈ G.lieC
  /-- The entry `K` is antisymmetric. -/
  skew : ∀ μ ν x, F.K μ ν x = -F.K ν μ x
  /-- The quadruple is admissible on the cubes of the field. -/
  adm : WalkFamilies.Admissible E.hD E.RW
    (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β)
    {x | x.cast D.size_eq_N0.symm ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)}
    (F.toQuad D)

/-- **Small data for the field in the frame** (Core `prop:parameter-field`(iii), (vi)):
`a e^{112κ}‖Ad_k⁻¹ 𝔟‖ ≤ c₁₂`. -/
def IsSmallCubeData (a : ℝ) (𝔟 : LBond D.toSeqDom → Mat) : Prop :=
  E.IsSmallData (D.torusRegion A₀)
    (D.torusCubes (CubeSystem.parameterCubes A₀ s)) a
    (ParameterFamilies.gaugeRow (F.toGauge D)⁻¹ 𝔟)

/-- **Small data and a small source for the function in the frame** (Core
`prop:parameter-field`(vii)): `a e^{112κ}(‖Ad_k⁻¹ 𝔟‖ + ‖G̃(s) Ad_k⁻¹ 𝔧‖) ≤ c₁₂`. -/
def IsSmallCubeSource (a : ℝ) (𝔧 : Form1 N C.size) (𝔟 : LBond D.toSeqDom → Mat) : Prop :=
  E.IsSmallSource (D.torusRegion A₀)
    (D.torusCubes (CubeSystem.parameterCubes A₀ s))
    (D.torusParameters s) (F.toQuad D) a
    (AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 𝔧))
    (ParameterFamilies.gaugeRow (F.toGauge D)⁻¹ 𝔟)

end Defs

variable {D} {E : ParameterFamilies D.toSeqDom hG C.eM n κ} {A₀ B B' : Finset (C.pi n hn).Idx}
  {s s' : (C.pi n hn).Idx → ℂ} {F F' : PairFrame N C.size} {𝔧 𝔧' : Form1 N C.size}
  {𝔟 𝔟' : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

private theorem region_eq : ParameterFamilies.region D.toSeqDom C.eM n (D.torusRegion A₀)
      (D.torusCubes (CubeSystem.parameterCubes A₀ s)) =
      D.torusRegion (CubeSystem.fieldCubes A₀ s) :=
  D.torusRegion_fieldCubes.symm

/-- **The field vanishes off its cubes** (Core `prop:parameter-field`(iii)). -/
theorem paramCubeField_apply_eq_zero {x : Site C.size}
    (hx : x ∉ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)) (μ : Fin 4) :
    D.paramCubeField E A₀ s F 𝔟 μ x = 0 := by
  rw [paramCubeField, Form1.cast_apply_eq]
  refine ParameterFamilies.framedField_apply_eq_zero (fun h ↦ hx ?_) μ
  rw [region_eq, D.ef_mem_torusRegion] at h
  simpa using h

/-- **The function with a source vanishes off its cubes** (Core `prop:parameter-field`(iii)). -/
theorem paramCubeSourceField_apply_eq_zero {x : Site C.size}
    (hx : x ∉ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)) (μ : Fin 4) :
    D.paramCubeSourceField E A₀ s F 𝔧 𝔟 μ x = 0 := by
  rw [paramCubeSourceField, Form1.cast_apply_eq]
  refine ParameterFamilies.framedSourceSolution_apply_eq_zero (fun h ↦ hx ?_) μ
  rw [region_eq, D.ef_mem_torusRegion] at h
  simpa using h

/-- **The set `Y(σ)` of a field** is the set of the sites of its cubes, on upstream's lattice. -/
theorem ySigma_torusRegion :
    YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀)
        (D.torusCubes (CubeSystem.parameterCubes A₀ s)) =
      {x | x.cast D.size_eq_N0.symm ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)} := by
  ext x
  rw [ParameterFamilies.ySigma_eq, region_eq]
  exact D.ef_mem_torusRegion

/-- The cube at the centre of a cube with a parameter does not belong to the centre of the field. -/
theorem gridIndex_notMem_of_mem_torusCubes {c : Tor (ellT D.toSeqDom.L D.toSeqDom.mT)}
    (hc : c ∈ D.torusCubes (CubeSystem.parameterCubes A₀ s)) :
    Scales.gridIndex (CubeSystem.le_of_le_k hn le_rfl : C.eM + n ≤ C.mT + C.k) c ∉ A₀ := by
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hc
  exact (Scales.gridIndex_emb_centre (S := C.toScales) _ i).symm ▸
    (CubeSystem.mem_parameterCubes.1 hi).1

/-- The parameters and the quadruple of a field on the cubes are those of
`prop:parameter-field`, on the torus. -/
theorem IsCubeFieldDefined.isDefinedAt (h : D.IsCubeFieldDefined E A₀ s F B) :
    E.IsDefinedAt (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s))
      (D.torusParameters s) (F.toQuad D) where
  cells := D.torusCubes_subset_paramCubes
  norm_lt _ hc := h.parameters.norm_lt _ (gridIndex_notMem_of_mem_torusCubes hc)
  lie := ⟨fun _ _ ↦ (G.lieCSubmodule hG).zero_mem, fun _ _ _ ↦ h.K_mem _ _ _,
    fun _ ↦ h.ψ_mem _, fun _ _ ↦ by
      change Form1.cast D.size_eq_N0 F.p _ _ ∈ _
      rw [Form1.cast_apply_eq]
      exact h.p_mem _ _⟩
  skew _ _ _ := h.skew _ _ _
  adm := by
    rw [ySigma_torusRegion]
    exact h.adm

variable (D) in
omit [NeZero N] in
/-- Two frames of one pair on a set of sites are two frames of one pair on upstream's lattice. -/
theorem _root_.CoreLean.WilsonLoop.PairFrame.AgreeOn.areFramesOn {X : Finset (Site C.size)}
    (h : PairFrame.AgreeOn G X F F') :
    ParameterFamilies.AreFramesOn G {x | x.cast D.size_eq_N0.symm ∈ X} (F.toQuad D) (F.toGauge D)
      (F'.toQuad D) (F'.toGauge D) where
  eqOn := by
    refine ⟨fun x hx ↦ h.ψ _ hx, fun μ x hx hx' ↦ ⟨?_, ?_⟩, fun μ ν x hx h₁ h₂ h₃ ↦ ?_⟩
    · rw [Set.mem_ofPred_eq, Site.cast_add_unit] at hx'
      have := h.config μ _ hx hx'
      change F.gauge _ * F.config.cast _ μ x * (F.gauge _)⁻¹ =
        F'.gauge _ * F'.config.cast _ μ x * (F'.gauge _)⁻¹
      rw [Config.cast_apply_eq, Config.cast_apply_eq, Site.cast_add_unit]
      exact this
    · rw [Set.mem_ofPred_eq, Site.cast_add_unit] at hx'
      change Ad (F.gauge _) (Form1.cast _ F.p μ x) = Ad (F'.gauge _) (Form1.cast _ F'.p μ x)
      rw [Form1.cast_apply_eq, Form1.cast_apply_eq]
      exact h.p μ _ hx hx'
    · rw [Set.mem_ofPred_eq, Site.cast_add_unit] at h₁ h₂
      rw [Set.mem_ofPred_eq, Site.cast_add_unit, Site.cast_add_unit] at h₃
      exact h.K μ ν _ hx h₁ h₂ h₃
  mem_complexified _ hx := h.mem_complexified _ hx
  norm_Ad_le _ hx := h.norm_Ad_le _ hx

/-- The first end of a bond of the layers lies in the cubes of the field, if it lies in its
region. -/
theorem centre_mem_of_mem_region {c : LBond D.toSeqDom}
    (hc : c.val.2.1 ∈ ParameterFamilies.region D.toSeqDom C.eM n (D.torusRegion A₀)
      (D.torusCubes (CubeSystem.parameterCubes A₀ s))) :
    (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) := by
  rw [region_eq, ← D.emb_centre_lbondSite] at hc
  exact Scales.emb_mem_toTorus.1 hc

/-- **The field `𝓗°(s; 𝔟)` depends on the pair on its cubes only, and not on the frame** (Core,
after `def:chain-fields`: it "depends on the pair in the union of `σ` and of the centre only";
`prop:parameter-field`(iv), (vi)): it is the same for two frames of one pair on the cubes of the
centre and of the parameters, for the same parameters and the same data at the bonds of the layers
which begin in these cubes. -/
theorem paramCubeField_eq (h : D.IsCubeFieldDefined E A₀ s F B)
    (h' : D.IsCubeFieldDefined E A₀ s' F' B') (hs : ∀ i ∉ A₀, s i = s' i)
    (hF : PairFrame.AgreeOn G ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)) F F')
    (hbb : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) → 𝔟 c = 𝔟' c)
    (h𝔟 : D.IsSmallCubeData E A₀ s F 16 𝔟) (h𝔟' : D.IsSmallCubeData E A₀ s' F' 1 𝔟') :
    D.paramCubeField E A₀ s F 𝔟 = D.paramCubeField E A₀ s' F' 𝔟' := by
  have hc := CubeSystem.parameterCubes_congr hs
  have h₁ := h'.isDefinedAt
  unfold IsSmallCubeData at h𝔟 h𝔟'
  rw [← hc] at h₁ h𝔟'
  rw [paramCubeField, paramCubeField, ← hc]
  refine congrArg _ (ParameterFamilies.framedField_eq h.isDefinedAt h₁ ?_
    (fun c hc ↦ hs _ (gridIndex_notMem_of_mem_torusCubes hc)) (fun c hc ↦ hbb c ?_) h𝔟 h𝔟')
  · rw [ySigma_torusRegion]
    exact hF.areFramesOn D
  · exact centre_mem_of_mem_region hc

/-- **The function `𝓗_𝔧(s; 𝔟)` depends on the pair on its cubes only, and not on the frame** (Core
`def:chain-fields` with `prop:parameter-field`(iv), (vii)): it is the same for two frames of one
pair on the cubes of the centre and of the parameters, for the same parameters, and the same data
and source there. -/
theorem paramCubeSourceField_eq (h : D.IsCubeFieldDefined E A₀ s F B)
    (h' : D.IsCubeFieldDefined E A₀ s' F' B') (hs : ∀ i ∉ A₀, s i = s' i)
    (hF : PairFrame.AgreeOn G ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)) F F')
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
  refine congrArg _ (ParameterFamilies.framedSourceSolution_eq h.isDefinedAt h₁ ?_
    (fun c hc ↦ hs _ (gridIndex_notMem_of_mem_torusCubes hc)) (fun μ x hx ↦ ?_)
    (fun c hc ↦ hbb c (centre_mem_of_mem_region hc)) h𝔟 h𝔟')
  · rw [ySigma_torusRegion]
    exact hF.areFramesOn D
  · rw [region_eq, D.ef_mem_torusRegion] at hx
    rw [Form1.cast_apply_eq, Form1.cast_apply_eq]
    exact hj μ _ hx

end DomainSeq

end CoreLean.WilsonLoop
