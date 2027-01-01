module

public import CoreLean.WilsonLoop.Core.CubeUnionTwoGrids
public import CoreLean.WilsonLoop.Core.DomainTerms
public import CoreLean.WilsonLoop.Core.FieldNearBounds
public import CoreLean.WilsonLoop.Core.PairHolomorphicNear
public import CoreLean.WilsonLoop.Core.PairSpaceNearTrivial
public import CoreLean.WilsonLoop.Core.RegularDataBridge
public import CoreLean.WilsonLoop.Core.SameNumbers
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.HolomorphicAnalytic

/-!
# The near derivatives of a family of regular terms — Core `prop:near-derivatives`

Core `prop:near-derivatives` (`Continuum Limit Drafts/BALABAN_CORE.tex`) for the families of regular
terms `RegularFamily` of a cube system, on the spaces of pairs `𝔘^c_{j+1}(X; α₀, α₁)`
(`pairSpace`).  Upstream's minimal configurations and polarisations read families of terms of the
sets of the continuum torus; a family of a cube system is such a family through
`CubeSystem.domainTerm` (`RegularFamily.toTermFamily`).  This file proves that it is regular at the
small fields (`HasFieldBounds`), and so has the facts of the single terms which the polarisation
uses (`HasNearBounds`).

## Main definitions

* `CubeSystem.siteAt C hj z`: the point of `T^{(j)}` of a point `z` of the torus.
* `RegularFamily.toTermFamily E`: the family of terms of upstream of a family `E` of the scale
  `j + 1`.

## Main statements

* `DomainSeq.isShiftOfSize_of_fieldBounds`: upstream's bounds `FieldBounds` of a field are the
  first three numbers of `eq:shift-domain`.
* `RegularFamily.fieldTerm_toTermFamily`: the value of the family at the pair of `e^{i a₀ 𝐀}`.
* `exists_ofCurrent_ofLiftForm_mem_pairSpace`: the pairs of the small fields lie in the spaces.
* `RegularFamily.IsRegular.toTermFamily_gaugePair`: a regular term is gauge invariant at the pairs
  of the small fields, with values in `𝔤^c`.
* `exists_hasFieldBounds_toTermFamily`: a family of regular terms is regular at the small fields.
* `exists_hasNearBounds_toTermFamily`: **Core `prop:near-derivatives` for a family of regular
  terms**, with constants which depend on `(α₀, α₁, E₀)` through `m = min{α₀, α₁, a}` and `E₀` only.

## Implementation notes

* The spaces of pairs of a cube system ask that the derived configurations have charts
  (`DerivedCharts`), which upstream's spaces `pairSpace₂` do not.  A family which is regular on ours
  need not be a family of regular terms of upstream (`RegularTerms`), and upstream's
  `near_derivatives` does not apply; the pairs of the small fields lie in our spaces
  (`exists_ofCurrent_expMul_mem_pairSpace`), and only these are read.

## References

* Core `prop:near-derivatives`, `def:regular-terms`, `prop:space-stability`(ii), `lem:cell-energy`.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator Pointwise Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField Lattices SequenceAverages SequenceIndex RetainedGauge

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The numbers of a field -/

/-- **Upstream's Hölder number of the gradient is a Hölder bound of ours**: if upstream's Hölder
number (`holderGradOn`) on `X'` of the gradient of the transported `A`, along the transported
configuration `V`, is at most `c ≥ 0`, and upstream's box of every pair of sites whose box hull
lies in `X` lies in `X'`, then `c` is a Hölder bound of `D_{V,μ} A_ν` on `X` (`HolderBoundOn` with
the cells `plaqCell`).  The converse is `holderGradOn_cast_le`. -/
theorem holderBoundOn_Dfw_of_holderGradOn_le {n : ℕ} [NeZero n] {S' : SeqDom}
    {h : n = SequenceAverages.N0 S'} {X : Finset (Site n)} {X' : Set (Tor (ellT S'.L S'.mT))}
    {V : Config N n} {A : Form1 N n} {j : ℕ} {β c : ℝ} (hc : 0 ≤ c)
    (hgeo : ∀ μ ν x x', (∀ z ∈ boxHull (((squareOffsets μ ν : Finset (Fin 4 → ℤ)) : Set _) ∪
      (displacement x x' +ᵥ ((squareOffsets μ ν : Finset (Fin 4 → ℤ)) : Set _))),
        LatticePaths.ofs x z ∈ X) →
      pairBox S' (squareOffsets μ ν) (squareOffsets_nonempty _ _) (x.cast h) (x'.cast h) ⊆ X')
    (hA : holderGradOn S' X' j (V.cast h) β (Form1.cast h A) ≤ c) :
    HolderBoundOn V X X (S'.L ^ j) (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (fun i ↦ Dfw (PairConcrete.aC S') V i.1 (A i.2)) c β := by
  subst h
  simp only [Site.cast_rfl] at hgeo
  rw [Config.cast_rfl, Form1.cast_rfl] at hA
  rw [plaqCell_eq_squareOffsets]
  exact HolderBoundOn.of_holderNormOn_le S'.Lpos hc hA fun i x x' _ _ hhull ↦
    hgeo i.1 i.2 x x' hhull

/-- **Upstream's bounds of a field are its numbers of `eq:shift-domain`** (Core
`prop:space-stability`): if the transported field `A` has upstream's bounds `FieldBounds` with `ρ`
on the closed union of the cells of `X`, with respect to the transported gauge field `V`, then the
numbers of `A` and `ψ' = 0` on `X` are at most `ρ`.  The converse is
`IsShiftOfSize.upstream_le`. -/
theorem DomainSeq.isShiftOfSize_of_fieldBounds {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    [NeZero R] (D : DomainSeq S e he R) {X : Finset (Site S.size)} {j : ℕ} {V : Config N S.size}
    {β ρ : ℝ} (hρ : 0 ≤ ρ) {A : Form1 N S.size}
    (h : FieldBounds D.toSeqDom (S.toTorus X) j (V.cast D.size_eq_N0) β ρ
      (Form1.cast D.size_eq_N0 A)) :
    IsShiftOfSize S V X j β ρ A 0 := by
  have hX := D.ef_preimage_toTorus X
  have hs := S.spacing_pos j
  have hs2 := pow_pos hs 2
  have haC : PairConcrete.aC D.toSeqDom = (S.spacing 0 : ℂ) := by
    rw [PairConcrete.aC, D.a0_toSeqDom]
  obtain ⟨h₁, h₂, h₃⟩ := h
  rw [D.sp_toSeqDom, ← le_div_iff₀' (by positivity)] at h₁ h₂ h₃
  refine ⟨fun b hb ↦ ?_, fun x _ μ ν hp ↦ ?_, ?_, fun x _ _ ↦ by simpa using hρ,
    HolderBoundOn.zero (by positivity), fun b _ _ ↦ by simpa using hρ⟩
  · rw [← le_div_iff₀' hs]
    refine le_trans ?_ ((le_supOn (a := (b.1, b.2.cast D.size_eq_N0))
      ((cast_mem_supportBondSet_of_eq hX).2 hb)).trans h₁)
    simp only [Form1.cast_apply_cast, le_refl]
  · rw [← le_div_iff₀' hs2]
    refine le_trans ?_ ((le_supOn (a := (μ, ν, x.cast D.size_eq_N0))
      ((plaqIn_fineSet_cast_iff hX).2 hp)).trans h₂)
    simp only [Transports.gradU, Dfw_cast, haC, SecondEntryForms.gradForms_K, le_refl]
  · have := holderBoundOn_Dfw_of_holderGradOn_le (by positivity)
      (fun μ ν x x' hz ↦ D.pairBox_subset_toTorus (squareOffsets_nonempty μ ν) hz) h₃
    rwa [haC] at this

/-! ### A family of regular terms as a family of terms of upstream -/

namespace CubeSystem

variable (C : CubeSystem)

/-- **The point of `T^{(j)}` of a point of the torus** (upstream's coordinates `crd`, on the points
of `T^{(j)}`), for the torus sequence of a cube system. -/
def siteAt {j : ℕ} (hj : j ≤ C.k) (z : Tor (ellT C.L C.mT)) : (C.cells j hj).Idx :=
  (crd C.seqDom j z).cast (C.toScales.cellNum_eq_nn hj).symm

/-- A point of `T^{(j)}` of the torus is the centre of the cell of its point. -/
theorem emb_centre_siteAt {j : ℕ} (hj : j ≤ C.k) {z : Tor (ellT C.L C.mT)}
    (hz : z ∈ T C.L C.k C.mT j) : C.emb ((C.cells j hj).centre (C.siteAt hj z)) = z :=
  (DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)).emb_centre_crd hj hz

/-- The point of the centre of a cell is the cell. -/
@[simp]
theorem siteAt_emb_centre {j : ℕ} (hj : j ≤ C.k) (y : (C.cells j hj).Idx) :
    C.siteAt hj (C.emb ((C.cells j hj).centre y)) = y := by
  refine (congrArg (fun x : Site _ ↦ x.cast (C.toScales.cellNum_eq_nn hj).symm)
    ((DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)).crd_emb_centre hj y)).trans ?_
  exact Site.cast_symm_cast _ _

end CubeSystem

namespace RegularFamily

variable {C : CubeSystem} {j : ℕ} {hj : j + 1 ≤ C.k}

/-- A family of regular terms on the spaces `𝔘` is one on smaller spaces. -/
theorem IsRegular.mono {n : ℕ} [NeZero n] {π c : CubeGrid n} {E : RegularFamily N π c}
    {G : GaugeGroup N} {𝔘 𝔘' : PairSets N π} {E₀ κ : ℝ} (hE : E.IsRegular G 𝔘 E₀ κ)
    (h : ∀ X, 𝔘' X ⊆ 𝔘 X) : E.IsRegular G 𝔘' E₀ κ where
  holomorphicNear X hX z hz := PairOn.HolomorphicNear.mono (hE.holomorphicNear X hX z hz) (h X)
  gauge_invariant X hX z hz q hq := hE.gauge_invariant X hX z hz q (h X hq)
  norm_le X hX z hz q hq := hE.norm_le X hX z hz q (h X hq)
  translationCovariant := hE.translationCovariant.mono h
  permutationCovariant := hE.permutationCovariant.mono h

/-- Every cube of `π_{j+1}` contains a point of `T^{(j+1)}`. -/
theorem _root_.CoreLean.WilsonLoop.CubeSystem.exists_mem_pointsIn_singleton (C : CubeSystem)
    {j : ℕ} (hj : j + 1 ≤ C.k) (b : (C.pi (j + 1) hj).Idx) :
    ∃ z, z ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).unionSites {b}) := by
  have hdvd : (C.cells (j + 1) hj).side ∣ (C.pi (j + 1) hj).side :=
    pow_dvd_pow C.L (Nat.le_add_left _ _)
  obtain ⟨z, hz⟩ := CubeGrid.parent_surjective hdvd b
  exact ⟨z, CubeGrid.mem_pointsIn.2 <| CubeGrid.mem_unionSites.2 <| Finset.mem_singleton.2 <|
    (CubeGrid.cubeOf_centre_eq_parent hdvd z).trans hz⟩

/-- The constant `E₀` of a family of regular terms on nonempty spaces is nonnegative: a cube of
`π_{j+1}` is a domain which contains a point of `T^{(j+1)}`. -/
theorem IsRegular.nonneg {G : GaugeGroup N}
    {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)}
    {𝔘 : PairSets N (C.pi (j + 1) hj)} {E₀ κ : ℝ} (hE : E.IsRegular G 𝔘 E₀ κ)
    (h𝔘 : ∀ X, (𝔘 X).Nonempty) : 0 ≤ E₀ := by
  obtain ⟨q, hq⟩ := h𝔘 {0}
  obtain ⟨z, hz⟩ := C.exists_mem_pointsIn_singleton hj 0
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans <|
    hE.norm_le {0} (Cubes.mem_domains.2 (Cubes.isConn_singleton 0)) z hz q hq) (Real.exp_pos _)

/-- **A family of regular terms of a cube system as a family of terms of upstream** (Core
`def:regular-terms`): on a domain `X` of `𝐃_{j+1}` the term is that of the cubes of `X`, at the pair
read on their bonds and at the point of `T^{(j+1)}` of `z`; on the other sets it is `0`
(`CubeSystem.domainTerm`). -/
def toTermFamily (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)) :
    TermFamily (N := N) C.seqDom :=
  C.domainTerm (DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)) hj
    fun F q z ↦ E F q (C.siteAt hj z)

variable (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))

/-- **The value of the family**: on the union of the cubes of a domain `F` and at the centre of the
cell `y` of `T^{(j+1)}`, it is the term `𝐄(F, ·, y)` at the pair read on the bonds of `F`. -/
theorem toTermFamily_apply {F : Finset (C.pi (j + 1) hj).Idx}
    (hF : F ∈ Cubes.domains (C.pi (j + 1) hj).num) (y : (C.cells (j + 1) hj).Idx)
    (q : RetainedSmallField.PairOn (N := N) C.seqDom
      (C.toTorus ((C.pi (j + 1) hj).unionSites F))) :
    E.toTermFamily (C.toTorus ((C.pi (j + 1) hj).unionSites F)) q
        (C.emb ((C.cells (j + 1) hj).centre y)) =
      E F ((pairOnEquiv (C.fineSet_toTorus _)).symm q) y := by
  refine (CubeSystem.domainTerm_toTorus_unionSites (Or.inr (Cubes.mem_domains.1 hF)) q _).trans ?_
  rw [C.siteAt_emb_centre]
  rfl

end RegularFamily

/-- The spacing `a₀` of the torus of a cube system as upstream's. -/
theorem CubeSystem.aC_seqDom (C : CubeSystem) :
    PairConcrete.aC C.seqDom = (C.spacing 0 : ℂ) :=
  congrArg _ (DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)).a0_toSeqDom

/-- The pair of a transported configuration and its current, read on the bonds of `X`, is the pair
of the configuration and its current. -/
theorem CubeSystem.pairOnEquiv_symm_restrictPair (C : CubeSystem) {G : GaugeGroup N}
    (hG : G.LieInput) (X : Finset (Site C.size)) (U : Config N C.size) :
    (pairOnEquiv (C.fineSet_toTorus X)).symm (restrictPair C.seqDom (C.toTorus X)
      (U.cast C.size_eq_N0) (current (PairConcrete.aC C.seqDom) hG (U.cast C.size_eq_N0))) =
      PairOn.ofCurrent (C.spacing 0 : ℂ) hG X U := by
  ext b : 2
  · exact Config.cast_apply_cast C.size_eq_N0 U _ _
  · rw [C.aC_seqDom]
    exact current_cast C.size_eq_N0 _ hG U _ _

/-- **The numbers of a field on a neighbourhood**: the fields with `‖𝐀‖_X < r` form a neighbourhood
of each of them. -/
theorem eventually_xNorm_lt {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}
    {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) {r : ℝ}
    {A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG} (hA : xNorm hG X j β A < r) :
    ∀ᶠ A' in 𝓝 A, xNorm hG X j β A' < r := by
  have hc : Continuous fun A' ↦ xNorm hG X j β A + xNormK S j * ‖A' - A‖ := by fun_prop
  have h₀ : xNorm hG X j β A + xNormK S j * ‖A - A‖ < r := by simpa using hA
  filter_upwards [(hc.tendsto A).eventually_lt_const h₀] with A' hA'
  refine lt_of_le_of_lt ?_ hA'
  have h := (xNorm_isSupOf hG X j β).add_smul_le (fun _ ↦ xNormF_nonneg S X j β _) A (A' - A) 1
  rw [one_smul, add_sub_cancel, norm_one, one_mul] at h
  exact h.trans (add_le_add le_rfl (xNorm_le_norm S hG X j hβ hβ₁ _))

/-! ### The regularity at the small fields -/

section Field

variable {G : GaugeGroup N} {hG : G.LieInput} {C : CubeSystem} {j : ℕ} {hj : j + 1 ≤ C.k}

/-- A field with values in `𝔤^c` on upstream's fine lattice as a `1`-form on the fine lattice of the
cube system. -/
def CubeSystem.ofLiftForm (C : CubeSystem)
    (A : Fin 4 → Site (SequenceAverages.N0 C.seqDom) → G.lieCSubmodule hG) : Form1 N C.size :=
  Form1.cast C.size_eq_N0.symm (liftForm hG A)

/-- The values of the `1`-form of a field with values in `𝔤^c` lie in `𝔤^c`. -/
theorem CubeSystem.ofLiftForm_mem_lieC
    (A : Fin 4 → Site (SequenceAverages.N0 C.seqDom) → G.lieCSubmodule hG) (μ : Fin 4)
    (x : Site C.size) : C.ofLiftForm A μ x ∈ G.lieC := by
  rw [ofLiftForm, Form1.cast_apply_eq]
  exact (A μ _).2

/-- The `1`-form of a field, transported back to upstream's fine lattice, is upstream's
`liftForm`. -/
theorem CubeSystem.cast_ofLiftForm
    (A : Fin 4 → Site (SequenceAverages.N0 C.seqDom) → G.lieCSubmodule hG) :
    Form1.cast C.size_eq_N0 (C.ofLiftForm A) = liftForm hG A := by
  funext μ x
  simp only [ofLiftForm, Form1.cast_apply_eq, Site.cast_cast_symm]

/-- The pair of `e^{i a₀ 𝐀}` of upstream, read on the bonds of `X`, is that of the cube system. -/
theorem CubeSystem.pairOnEquiv_symm_fieldPair [NeZero N] (X : Finset (Site C.size))
    (A : Fin 4 → Site (SequenceAverages.N0 C.seqDom) → G.lieCSubmodule hG) :
    (pairOnEquiv (C.fineSet_toTorus X)).symm
        (fieldPair (S := C.seqDom) hG (C.toTorus X) (liftForm hG A)) =
      PairOn.ofCurrent (C.spacing 0 : ℂ) hG X
        (expMul (C.spacing 0 : ℂ) (C.ofLiftForm A) 1) := by
  have hU : (expMul (C.spacing 0 : ℂ) (C.ofLiftForm A) 1).cast C.size_eq_N0 =
      expMul (PairConcrete.aC C.seqDom) (liftForm hG A) (fun _ _ ↦ 1) := by
    rw [expMul_cast, C.cast_ofLiftForm, Config.cast_one, C.aC_seqDom]
    rfl
  rw [← C.pairOnEquiv_symm_restrictPair, hU]
  rfl

variable (C hj) in
/-- **The points of `T^{(j+1)}` of upstream are the cells of our grid.** -/
def CubeSystem.levelCellEquiv : Site (MultiscaleAverages.nn
      (SequenceAverages.hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1)) ≃
    (C.cells (j + 1) hj).Idx :=
  Site.castEquiv
    ((DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)).cellNum_eq_nn hj).symm

/-- The point of the torus of a point of `T^{(j+1)}` is the centre of its cell. -/
theorem CubeSystem.levelPoint_eq_emb_centre (y : Site (MultiscaleAverages.nn
      (SequenceAverages.hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1))) :
    levelPoint C.seqDom (j + 1) y =
      C.emb ((C.cells (j + 1) hj).centre (C.levelCellEquiv hj y)) := by
  refine Eq.trans ?_ ((DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0
    (Nat.zero_le _)).levelPoint_cast hj (C.levelCellEquiv hj y))
  exact congrArg _ (Site.cast_symm_cast _ _).symm

variable (C) in
/-- The union of the cubes of a domain `F` is a domain of upstream at the points of `F`. -/
theorem CubeSystem.toTorus_unionSites_mem_polDomains
    {y : Site (MultiscaleAverages.nn
      (SequenceAverages.hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1))}
    {F : Finset (C.pi (j + 1) hj).Idx} (hF : F ∈ Cubes.domains (C.pi (j + 1) hj).num)
    (hy : C.levelCellEquiv hj y ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).unionSites F)) :
    C.toTorus ((C.pi (j + 1) hj).unionSites F) ∈
      polDomains C.seqDom hj (levelPoint C.seqDom (j + 1) y) := by
  refine (mem_polDomains _ _ _ _).2 ⟨(DomainSeq.isLocDomain_iff
    (D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)) hj).2
      ⟨F, Or.inr (Cubes.mem_domains.1 hF), rfl⟩, ?_⟩
  rw [C.levelPoint_eq_emb_centre (hj := hj)]
  exact Scales.emb_mem_toTorus.2 (CubeGrid.mem_pointsIn.1 hy)

/-- **The domains of upstream which contain a point of `T^{(j+1)}`** are the unions of the cubes of
the domains of `𝐃_{j+1}` which contain the centre of its cell. -/
theorem CubeSystem.exists_of_mem_polDomains {y : Site (MultiscaleAverages.nn
      (SequenceAverages.hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1))}
    {X : Set (Tor (ellT C.seqDom.L C.seqDom.mT))}
    (hX : X ∈ polDomains C.seqDom hj (levelPoint C.seqDom (j + 1) y)) :
    ∃ F ∈ Cubes.domains (C.pi (j + 1) hj).num,
      X = C.toTorus ((C.pi (j + 1) hj).unionSites F) ∧
      ∃ z ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).unionSites F),
        levelPoint C.seqDom (j + 1) y = C.emb ((C.cells (j + 1) hj).centre z) := by
  obtain ⟨hXl, hyX⟩ := (mem_polDomains C.seqDom hj _ X).1 hX
  obtain ⟨F, hF, rfl⟩ := (DomainSeq.isLocDomain_iff
    (D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)) hj).1 hXl
  have hz := C.emb_centre_siteAt hj (levelPoint_mem_lattice C.seqDom hj y)
  rw [← hz] at hyX
  have hyF := Scales.emb_mem_toTorus.1 hyX
  refine ⟨F, Cubes.mem_domains.2 (hF.resolve_left ?_), rfl, _, CubeGrid.mem_pointsIn.2 hyF, hz.symm⟩
  rintro rfl
  simp at hyF

/-- **The function of the field of a family** (Core `prop:near-derivatives`): on the union of the
cubes of a domain `F` and at the centre of the cell `z` of `T^{(j+1)}`, upstream's function
`𝐀 ↦ 𝐄(X, (e^{i a₀ 𝐀}, J(e^{i a₀ 𝐀})), z)` is that of the family `E`. -/
theorem RegularFamily.fieldTerm_toTermFamily [NeZero N]
    (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)) {F : Finset (C.pi (j + 1) hj).Idx}
    (hF : F ∈ Cubes.domains (C.pi (j + 1) hj).num) (z : (C.cells (j + 1) hj).Idx)
    (A : Fin 4 → Site (SequenceAverages.N0 C.seqDom) → G.lieCSubmodule hG) :
    fieldTerm hG E.toTermFamily (C.toTorus ((C.pi (j + 1) hj).unionSites F))
        (C.emb ((C.cells (j + 1) hj).centre z)) A =
      E F (PairOn.ofCurrent (C.spacing 0 : ℂ) hG _
        (expMul (C.spacing 0 : ℂ) (C.ofLiftForm A) 1)) z :=
  (E.toTermFamily_apply hF z _).trans (by rw [C.pairOnEquiv_symm_fieldPair])

/-- The pair of `e^{i a₀ 𝐀}` depends holomorphically on the field `𝐀`. -/
theorem CubeSystem.analyticAt_toAmbient_ofLiftForm [NeZero N] (X : Finset (Site C.size))
    (A : Fin 4 → Site (SequenceAverages.N0 C.seqDom) → G.lieCSubmodule hG) :
    AnalyticAt ℂ (fun A ↦ (PairOn.ofCurrent (C.spacing 0 : ℂ) hG X
      (expMul (C.spacing 0 : ℂ) (C.ofLiftForm A) 1)).toAmbient) A := by
  refine PairOn.analyticAt_toAmbient_ofCurrent _ _ _ (expMul_family_analyticAt _ (fun _ ↦ 1) _
    (fun _ _ ↦ analyticAt_const) fun μ x ↦ ?_)
  simp only [ofLiftForm, Form1.cast_apply_eq]
  exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 ((liftFormL hG).analyticAt A) μ) _

end Field

section Main

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The pairs of the small fields lie in the spaces of pairs** (Core `prop:space-stability`(ii) at
the trivial pair, for the number `‖𝐀‖_X` of `eq:shift-domain`): there are numbers `a, c > 0`, which
depend on `P₀` only, such that for `0 < α₀, α₁ ≤ a` the pair of `e^{i a₀ 𝐀}` lies in
`𝔘^c_{j+1}(X; α₀, α₁)` if `‖𝐀‖_X < c min{α₀, α₁}`. -/
theorem exists_ofCurrent_ofLiftForm_mem_pairSpace (hG : G.LieInput) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ {C : CubeSystem} (P : PairSpaceParams N C G), C.L = R₀.L →
      P.setting.consts.SameNumbers P₀ → 28 ≤ C.L →
    ∀ {j : ℕ} (hj : j + 1 ≤ C.k) {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (F : Finset (C.pi (j + 1) hj).Idx)
      (A : Fin 4 → Site (SequenceAverages.N0 C.seqDom) → G.lieCSubmodule hG),
      xNorm (S := C.seqDom) hG (C.toTorus ((C.pi (j + 1) hj).unionSites F)) (j + 1) P.βd A <
        c * min α₀ α₁ →
      PairOn.ofCurrent (C.spacing 0 : ℂ) hG ((C.pi (j + 1) hj).unionSites F)
        (expMul (C.spacing 0 : ℂ) (C.ofLiftForm A) 1) ∈
          pairSpace P (j + 1) ((C.pi (j + 1) hj).unionSites F) α₀ α₁ α₀ := by
  obtain ⟨a, c, ha, hc, H⟩ := exists_ofCurrent_expMul_mem_pairSpace G hG R₀ P₀ hP₀
  refine ⟨a, c, ha, hc, fun {C} P hCL hP h28 j hj α₀ α₁ hα₀ hα₁ hα₀a hα₁a F A hA ↦ ?_⟩
  refine H P hCL hP h28 hj _ hα₀.le hα₁.le hα₀a hα₁a (C.ofLiftForm_mem_lieC A) <|
    (DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)).isShiftOfSize_of_fieldBounds
      (mul_pos hc (lt_min hα₀ hα₁)).le ?_
  have h := fieldBounds_of_xNormF C.seqDom hA.le
  rw [liftFormL_apply, ← C.cast_ofLiftForm] at h
  rw [Config.cast_one]
  exact h

omit [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- **A regular term is invariant under the gauge transformations with values in `G` at the pair of
every small field** (Core `def:regular-terms`(ii)), also at the fields with values in `𝔤^c`. -/
theorem RegularFamily.IsRegular.toTermFamily_gaugePair {hG : G.LieInput} {C : CubeSystem} {j : ℕ}
    {hj : j + 1 ≤ C.k} {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)}
    {𝔘 : PairSets N (C.pi (j + 1) hj)} {E₀ κ : ℝ} (hE : E.IsRegular G 𝔘 E₀ κ)
    {F : Finset (C.pi (j + 1) hj).Idx} (hF : F ∈ Cubes.domains (C.pi (j + 1) hj).num)
    {z : (C.cells (j + 1) hj).Idx}
    (hz : z ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).unionSites F))
    {A : Fin 4 → Site (SequenceAverages.N0 C.seqDom) → G.lieCSubmodule hG}
    (hA : PairOn.ofCurrent (C.spacing 0 : ℂ) hG ((C.pi (j + 1) hj).unionSites F)
      (expMul (C.spacing 0 : ℂ) (C.ofLiftForm A) 1) ∈ 𝔘 F)
    {w : Site (SequenceAverages.N0 C.seqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hw : ∀ x, w x ∈ G.carrier) :
    E.toTermFamily (C.toTorus ((C.pi (j + 1) hj).unionSites F))
        (gaugePair C.seqDom w (fieldPair (S := C.seqDom) hG _ (liftForm hG A)))
        (C.emb ((C.cells (j + 1) hj).centre z)) =
      fieldTerm hG E.toTermFamily (C.toTorus ((C.pi (j + 1) hj).unionSites F))
        (C.emb ((C.cells (j + 1) hj).centre z)) A := by
  rw [E.fieldTerm_toTermFamily hF, E.toTermFamily_apply hF]
  refine (congrArg (E F · z) ((pairOnEquiv_symm_gaugePair _ w _).trans
    (congrArg _ (C.pairOnEquiv_symm_fieldPair _ A)))).trans ?_
  exact hE.gauge_invariant F hF z hz _ hA _ fun x ↦ hw _

/-- **A family of regular terms is regular at the small fields** (Core `prop:near-derivatives`,
the function of the field; `prop:space-stability`(ii)): there are numbers `a, c > 0`, which depend
on `P₀` only, such that for `0 < α₀, α₁ ≤ a` the terms of a family of regular terms with the
constants `(α₀, α₁, E₀, κ)` are holomorphic, bounded by `E₀ e^{−κ d(X)}` and gauge invariant at
the pairs of the fields with `‖𝐀‖_X ≤ c min{α₀, α₁}`. -/
theorem exists_hasFieldBounds_toTermFamily (hG : G.LieInput) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ {C : CubeSystem} (P : PairSpaceParams N C G), C.L = R₀.L →
      P.setting.consts.SameNumbers P₀ → 28 ≤ C.L →
    ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
      {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
      E.IsRegular G (fun X ↦ pairSpace P (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀) E₀ κ →
      HasFieldBounds P.setting.pair hj E.toTermFamily (c * min α₀ α₁) E₀ κ := by
  obtain ⟨a, c, ha, hc, H⟩ := exists_ofCurrent_ofLiftForm_mem_pairSpace (G := G) hG R₀ P₀ hP₀
  refine ⟨a, c / 2, ha, half_pos hc, ?_⟩
  intro C P hCL hP h28 j hj E α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a hE
  have hm : 0 < c * min α₀ α₁ := mul_pos hc (lt_min hα₀ hα₁)
  have hlt : ∀ {t : ℝ}, t ≤ c / 2 * min α₀ α₁ → t < c * min α₀ α₁ := fun ht ↦ by linarith
  have hmem := H P hCL hP h28 hj hα₀ hα₁ hα₀a hα₁a
  refine ⟨fun y X hX A hA ↦ ?_, fun y X hX A hA ↦ ?_, fun y X hX A hA w hw ↦ ?_⟩ <;>
    obtain ⟨F, hF, rfl, z, hz, hyz⟩ := C.exists_of_mem_polDomains hX <;> rw [hyz]
  · rw [show fieldTerm hG E.toTermFamily _ _ = _ from
      funext fun A ↦ E.fieldTerm_toTermFamily hF z A]
    obtain ⟨V, hV, hVo, hAV⟩ := eventually_nhds_iff.1
      (eventually_xNorm_lt P.βd_pos.le P.βd_lt_one.le (hlt hA))
    have h := (PairOn.HolomorphicNear.holomorphicOn (hE.holomorphicNear F hF z
        hz)).differentiableOn_comp (U := V)
      (fun A' _ ↦ (C.analyticAt_toAmbient_ofLiftForm _ A').differentiableAt.differentiableWithinAt)
      fun A' hA' ↦ ⟨hmem F A' (hV A' hA'), PairOn.memComplexified_ofCurrent _ _ <|
        expMul_mem_complexified hG (fun _ _ ↦ G.complexified.one_mem)
          (C.ofLiftForm_mem_lieC A')⟩
    exact h.analyticOnNhd_of_finiteDimensional hVo A hAV
  · rw [E.fieldTerm_toTermFamily hF]
    exact (hE.norm_le F hF z hz _ (hmem F A (hlt hA))).trans_eq <| by
      congr 3
      exact (DomainSeq.linearSize_toTorus_unionSites
        (D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)) hj
        (Or.inr (Cubes.mem_domains.1 hF))).symm
  · exact hE.toTermFamily_gaugePair hF hz (hmem F A (hlt hA)) hw

/-- **Core `prop:near-derivatives` for a family of regular terms** of the scale `j + 1`, at the
minimal configurations of the sequence with `Ω₁ = ⋯ = Ω_{j+1} = 𝕋`: there are numbers
`a, c₀, C₀ > 0`, which depend on `P₀` only, such that a family with any constants `α₀, α₁ > 0` and
`E₀, κ` has the facts `HasNearBounds` with the radius `c₀ m` and the constant `(C₀ / m)² E₀`,
`m = min{α₀, α₁, a}`, and the rate `½ δ`, `δ` the rate of `P₀`.  The Core asks `α₀, α₁ ≤ a₆`; a
family with larger constants is one with `m`. -/
theorem exists_hasNearBounds_toTermFamily (hG : G.LieInput) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a c₀ C₀ : ℝ, 0 < a ∧ 0 < c₀ ∧ 0 < C₀ ∧
    ∀ {C : CubeSystem} (P : PairSpaceParams N C G), C.L = R₀.L →
      P.setting.consts.SameNumbers P₀ → 28 ≤ C.L → P.βd ≤ P₀.βb →
    ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (c : ZoneChart C.seqDom P.setting.pair univ (j + 1) hj)
      (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)) {α₀ α₁ E₀ κ : ℝ},
      0 < α₀ → 0 < α₁ →
      E.IsRegular G (fun X ↦ pairSpace P (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀) E₀ κ →
      HasNearBounds c E.toTermFamily (c₀ * min (min α₀ α₁) a)
        ((C₀ / min (min α₀ α₁) a) ^ 2 * E₀) κ (P₀.δ / 2) := by
  obtain ⟨a₁, c₁, ha₁, hc₁, hF⟩ := exists_hasFieldBounds_toTermFamily (G := G) hG R₀ P₀ hP₀
  obtain ⟨a, c₀, C₀, ha, haa, hc₀, hC₀, H⟩ := exists_hasNearBounds_of_hasFieldBounds hG
    G.isClosed_mats G.isConnected_carrier R₀ P₀ hP₀ ha₁ hc₁
  refine ⟨a, c₀, C₀, ha, hc₀, hC₀, ?_⟩
  intro C P hCL hP h28 hβ j hj c E α₀ α₁ E₀ κ hα₀ hα₁ hE
  have hϱ := P.setting.layer_ϱb.ge
  have h₀ : min (min α₀ α₁) a ≤ α₀ := (min_le_left _ _).trans (min_le_left _ _)
  have h₁ : min (min α₀ α₁) a ≤ α₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hm : 0 < min (min α₀ α₁) a := lt_min (lt_min hα₀ hα₁) ha
  have hma := (min_le_right (min α₀ α₁) a).trans haa
  have hEm := hF P hCL hP h28 hj E hm hm hma hma (hE.mono fun X ↦ pairSpace_mono h₀ h₁ h₀)
  rw [min_self] at hEm
  have hE₀ := hE.nonneg fun _ ↦ ⟨_, PairOn.trivial_mem_pairSpace hα₀.le hα₁.le hα₀.le⟩
  exact H C.seqDom P.setting.pair hCL hP hϱ
    (P.setting.pair.two_mul_mul_pow_mc_le (by rw [C.seqDom_L]; omega))
    (hβ.trans_eq hP.βb_eq.symm) (Nat.succ_pos j) hj c hm
    (min_le_right _ _) hE₀ _ hEm

end Main

end WilsonLoop

end CoreLean
