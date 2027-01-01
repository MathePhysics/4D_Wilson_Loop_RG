module

public import CoreLean.WilsonLoop.Core.BoxBackgroundExtension
public import CoreLean.WilsonLoop.Core.FreeHessianBase
public import CoreLean.WilsonLoop.Core.ScalesShift
public import CoreLean.WilsonLoop.Core.SupportFieldCast
public import CoreLean.WilsonLoop.Proof.BoxTestComparison

/-!
# Comparison of the box tests of two runs through the extensions of one run

In Supplement `sec:two-run-density-operation` (the paragraph before `eq:box-aligned`) the outer
box test `f_{n,Λ}` of Core `def:box-background`(i) is compared between two runs A and B. For a
positive difference `χ^B_{n,Λ} - χ^A_{n,Λ}` one takes the B extensions below the upper cutoff.
Each has coarse plaquettes at most `5 ε_n` by the argument of Core `prop:box-background`(i): in
`X ∖ Ω_n` by the B box test, and in the outer collar by the A cube tests on the original A
support, since those plaquettes read only common outer bonds. The same extension therefore has
admissible data in A, and a curvature comparison at it gives `f^A ≤ f^B + δ·2ε_n`.

## Main results

* `Scales.PlaqSmallOn.cast`: a plaquette bound transported along an equality of lattice sizes,
  for sets whose plaquettes correspond.
* `Scales.IsShift.plaqCornerSites_subset_blockPreimage_iff`: the correspondence for runs on
  shifted scales, through the block preimages.
* `Label.IsSmallOld.plaqSmallOn_of_plaqSmallOn_sdiff`: a bound `5 ε_n` in `X ∖ Ω_n` on an
  extension into `Λ_X` extends to `X` where the cube tests on `X ∩ Ω_n^{∼4}` do not vanish
  (the case split of Core `prop:box-background`(i)).
* `Label.IsSmallOld.plaqSmallOn_cast_of_plaqTestValue_lt`,
  `Label.IsSmallOld.isFreeDefined_cast_of_plaqTestValue_lt`: every B extension below the upper
  cutoff is admissible for A.
* `CubeTestParams.posPart_boxTestFactor_sub_boxTestFactor_le`: the one-sided comparison of the
  box cutoffs `(χ^B_{n,Λ} - χ^A_{n,Λ})⁺ ≤ δ / κ_s`.

## Implementation notes

The two runs have their own cube systems `C`, `D`, orders `n`, `k`, labels, components and test
parameters. The lattices of the coarse fields are identified by an equality `e` of their sizes;
the B fields are read in A by `GField.cast e`. Three facts about the two runs are hypotheses:
the B extensions into `Λ^B` are A extensions into `Λ^A`, the A plaquettes of `X^A ∖ Ω^A_n` are
B plaquettes of `X^B ∖ Ω^B_k`, and the curvature comparison of Supplement
`cor:core-minimisers-support` and `cor:core-tested` at a common admissible extension. The A
collar test enters as `testProduct ≠ 0`, which holds on the support of the A density.

## References

* Supplement `sec:two-run-density-operation` (before `eq:box-aligned`), `eq:excess-tests`,
  `prop:two-run-density-operation`, `cor:core-minimisers-support`, `cor:core-tested`.
* Core `def:box-background`(i), `prop:box-background`(i).
-/

@[expose] public section

open Finset
open scoped ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-! ### Plaquette bounds along an equality of sizes -/

/-- **A plaquette bound along an equality of lattice sizes.** If every positive plaquette of
`T^{(n)}` with corners in `T` comes from a plaquette of `T'^{(k)}` with corners in `T'`, a bound
of the plaquettes of `W` in `T'` is a bound of those of the transported field in `T`. -/
theorem Scales.PlaqSmallOn.cast {S S' : Scales} {n k : ℕ} {hn : n ≤ S.k} {hk : k ≤ S'.k}
    {T : Finset (Site S.size)} {T' : Finset (Site S'.size)} {s : ℝ}
    {W : GField G (S'.cellNum k)} (e : S'.cellNum k = S.cellNum n)
    (hT : ∀ (x : Site (S'.cellNum k)) (μ ν : Fin 4), μ < ν →
      DomainSeq.plaqCornerSites n hn (x.cast e, μ, ν) ⊆ T →
        DomainSeq.plaqCornerSites k hk (x, μ, ν) ⊆ T')
    (h : S'.PlaqSmallOn k hk T' s W) : S.PlaqSmallOn n hn T s (W.cast e) := by
  refine Scales.plaqSmallOn_iff.2 fun ⟨y, μ, ν⟩ hμν hy ↦ ?_
  rw [← Site.cast_cast_symm e y] at hy ⊢
  rw [plaqDev_cast_apply_cast]
  exact Scales.plaqSmallOn_iff.1 h _ hμν (hT _ μ ν hμν hy)

/-- **The plaquettes of block preimages on shifted scales** (Supplement `def:equal-data`,
`sec:two-run-density-operation`). Run B has one more step (`S.IsShift S'`), so the lattice
`T^{(j+1)}` of B is the lattice `T^{(j)}` of A (`IsShift.cellNum_succ`). A plaquette of B has its
corners in the block preimage of `T` iff its A reading has its corners in `T`: the blocks of its
corners are the A corners (`IsShift.image_plaqCornerSites_cast`). With a B region containing
the block preimage of the A region, this gives the corner condition of
`Scales.PlaqSmallOn.cast` for shifted runs. -/
theorem Scales.IsShift.plaqCornerSites_subset_blockPreimage_iff {S S' : Scales}
    (h : S.IsShift S') {j : ℕ} (hj : j ≤ S.k) (hj' : j + 1 ≤ S'.k) {T : Finset (Site S.size)}
    (x : Site (S'.cellNum (j + 1))) (μ ν : Fin 4) :
    DomainSeq.plaqCornerSites (j + 1) hj' (x, μ, ν) ⊆ blockPreimage S.L S'.size T ↔
      DomainSeq.plaqCornerSites j hj (x.cast (h.cellNum_succ j), μ, ν) ⊆ T := by
  rw [← h.image_plaqCornerSites_cast hj hj', Site.cast_cast_symm, image_subset_iff]
  simp only [subset_iff, mem_blockPreimage]

/-! ### The collar of a small old component -/

namespace Label.IsSmallOld

variable [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {Q : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld Q X)
include hX

/-- **The collar of the box** (Core, `prop:box-background`(i), the two cases of its proof). Let
`W` extend `V` into `Λ_X` with plaquettes at most `5 ε_n` in `X ∖ Ω_n`. Where the cube tests of
`V` on `X ∩ Ω_n^{∼4}` do not vanish, the plaquettes of `W` with a corner in `Ω_n` are at most
`(5/2) ε_n` (`plaqDev_le_of_corner_mem_Ω`), so `W` has plaquettes at most `5 ε_n` in `X`. -/
theorem plaqSmallOn_of_plaqSmallOn_sdiff {P : CubeTestParams C G} (hP : P.ParameterBounds)
    (hR : 7 ≤ C.R n) {κ ε : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 4) (hε : 0 < ε)
    {V W : GField G (C.cellNum n)}
    (he : W ∈ GField.extensions (C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox Q X)) V)
    (ht : P.testProduct n ℓ.ord_le κ (ENNReal.ofReal ε)
      ((C.pi n ℓ.ord_le).unionSites X ∩ (C.r n ℓ.ord_le).unionSites
        (Cubes.enlargeIter 4 ((C.r n ℓ.ord_le).inner (ℓ.Ω n)))) V ≠ 0)
    (hW : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n) (5 * ε) W) :
    C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (5 * ε) W := by
  refine Scales.plaqSmallOn_iff.2 fun p hp hpX ↦ ?_
  by_cases hd : Disjoint (DomainSeq.plaqCornerSites n ℓ.ord_le p) (ℓ.Ω n)
  · exact Scales.plaqSmallOn_iff.1 hW p hp (subset_sdiff.2 ⟨hpX, hd⟩)
  · obtain ⟨z, hz, hzΩ⟩ := not_disjoint_iff.1 hd
    exact (hX.plaqDev_le_of_corner_mem_Ω hP hR hκ hκ' hε he ht hp.ne hz
      (mem_inter.2 ⟨hpX hz, hzΩ⟩)).trans (by linarith)

/-! ### The extensions of the other run below the upper cutoff -/

variable {D : CubeSystem} {k : ℕ} {b : Label D k} {Q' : OperationParams}
  {Y : Finset (D.pi k b.ord_le).Idx} {P : CubeTestParams C G} {P' : CubeTestParams D G}
  {v : TransportRule G D.toScales} {V : GField G (C.cellNum n)} {W : GField G (D.cellNum k)}
  {e : D.cellNum k = C.cellNum n} {κ ε : ℝ}

/-- **An extension of the other run below the upper cutoff has plaquettes at most `5 ε_n` in
`X`** (Supplement `sec:two-run-density-operation`, before `eq:box-aligned`, by the argument of
Core `prop:box-background`(i)). Let `W` extend the B field into `Λ_Y` with `U_{k,Y}(W)` defined
and its plaquette value in `Y ∖ Ω_k` below `(1 + κ_s)·2ε`. Then `W` has plaquettes at most `5ε`
in `Y ∖ Ω_k` (`plaqSmallOn_sdiff_of_plaqTestValue_le` for B). Read in A, these bound the
plaquettes of `X ∖ Ω_n`, and the A cube tests on the original A support bound those of the
collar, since `W` is an A extension into `Λ_X`. -/
theorem plaqSmallOn_cast_of_plaqTestValue_lt (hY : b.IsSmallOld Q' Y)
    (hP : P.ParameterBounds) (hP' : P'.ParameterBounds) (hR : 7 ≤ C.R n) (hR' : 3 ≤ D.R k)
    (hκ : 0 < κ) (hκ' : κ ≤ 1 / 4) (hε : 0 < ε)
    (ht : P.testProduct n ℓ.ord_le κ (ENNReal.ofReal ε)
      ((C.pi n ℓ.ord_le).unionSites X ∩ (C.r n ℓ.ord_le).unionSites
        (Cubes.enlargeIter 4 ((C.r n ℓ.ord_le).inner (ℓ.Ω n)))) V ≠ 0)
    (he : W.cast e ∈ GField.extensions (C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox Q X)) V)
    (hT : ∀ (x : Site (D.cellNum k)) (μ ν : Fin 4), μ < ν →
      DomainSeq.plaqCornerSites n ℓ.ord_le (x.cast e, μ, ν) ⊆
          (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n →
        DomainSeq.plaqCornerSites k b.ord_le (x, μ, ν) ⊆
          (D.pi k b.ord_le).unionSites Y \ b.Ω k)
    (hdef : P'.IsFreeDefined v k b.ord_le ((D.pi k b.ord_le).unionSites Y) W)
    (hlt : D.plaqTestValue k ((D.pi k b.ord_le).unionSites Y \ b.Ω k)
        (P'.freeMinimiser v k b.ord_le ((D.pi k b.ord_le).unionSites Y) W) <
      (1 + ENNReal.ofReal κ) * ENNReal.ofReal (2 * ε)) :
    C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (5 * ε) (W.cast e) := by
  have hcut : (1 + ENNReal.ofReal κ) * ENNReal.ofReal (2 * ε) =
      ENNReal.ofReal (2 * (1 + κ) * ε) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hκ.le,
      ← ENNReal.ofReal_mul (by linarith)]
    ring_nf
  have hB := hY.plaqSmallOn_sdiff_of_plaqTestValue_le hP' hR' hκ' hε.le hdef (hcut ▸ hlt.le)
  exact hX.plaqSmallOn_of_plaqSmallOn_sdiff hP hR hκ hκ' hε he ht (hB.cast e hT)

/-- **An extension of the other run below the upper cutoff is admissible** (Supplement
`sec:two-run-density-operation`, before `eq:box-aligned`: "the same extension has admissible
straight data in A"). With the bound of `plaqSmallOn_cast_of_plaqTestValue_lt`, `U_{n,X}` is
defined at the extension read in A, by Core `prop:free-data` at the threshold `5ε ≤ a^v_1`. -/
theorem isFreeDefined_cast_of_plaqTestValue_lt (hY : b.IsSmallOld Q' Y)
    {u : TransportRule G C.toScales} {B₃ : ℝ}
    (H : (P.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).MinimiserUniquenessHyp P.hr
      ((C.pi n ℓ.ord_le).unionSites X) P.hG P.a₀v P.a₁v B₃) (hε₁ : 5 * ε ≤ P.a₁v)
    (hP : P.ParameterBounds) (hP' : P'.ParameterBounds) (hR : 7 ≤ C.R n) (hR' : 3 ≤ D.R k)
    (hκ : 0 < κ) (hκ' : κ ≤ 1 / 4) (hε : 0 < ε)
    (ht : P.testProduct n ℓ.ord_le κ (ENNReal.ofReal ε)
      ((C.pi n ℓ.ord_le).unionSites X ∩ (C.r n ℓ.ord_le).unionSites
        (Cubes.enlargeIter 4 ((C.r n ℓ.ord_le).inner (ℓ.Ω n)))) V ≠ 0)
    (he : W.cast e ∈ GField.extensions (C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox Q X)) V)
    (hT : ∀ (x : Site (D.cellNum k)) (μ ν : Fin 4), μ < ν →
      DomainSeq.plaqCornerSites n ℓ.ord_le (x.cast e, μ, ν) ⊆
          (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n →
        DomainSeq.plaqCornerSites k b.ord_le (x, μ, ν) ⊆
          (D.pi k b.ord_le).unionSites Y \ b.Ω k)
    (hdef : P'.IsFreeDefined v k b.ord_le ((D.pi k b.ord_le).unionSites Y) W)
    (hlt : D.plaqTestValue k ((D.pi k b.ord_le).unionSites Y \ b.Ω k)
        (P'.freeMinimiser v k b.ord_le ((D.pi k b.ord_le).unionSites Y) W) <
      (1 + ENNReal.ofReal κ) * ENNReal.ofReal (2 * ε)) :
    P.IsFreeDefined u n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (W.cast e) :=
  hX.isFreeDataRegion.isFreeDefined_of_plaqSmallOn H
    (hX.plaqSmallOn_cast_of_plaqTestValue_lt hY hP hP' hR hR' hκ hκ' hε ht he hT hdef hlt) hε₁

end Label.IsSmallOld

/-- The plaquette value `(a_n/a₀)² sup_{p ⊂ T} |U(∂p) - 1|` is nonnegative. -/
theorem CubeSystem.plaqValue_nonneg (C : CubeSystem) (n : ℕ) {Z T : Finset (Site C.size)}
    (U : SupportField G Z) : 0 ≤ C.plaqValue n T U := by
  unfold CubeSystem.plaqValue
  positivity

/-! ### The comparison of the box cutoffs -/

namespace CubeTestParams

variable [CompactSpace G.carrier] [NeZero N] {C D : CubeSystem} {n k : ℕ} {a : Label C n}
  {b : Label D k} {Q Q' : OperationParams} {X : Finset (C.pi n a.ord_le).Idx}
  {Y : Finset (D.pi k b.ord_le).Idx}

/-- **One-sided comparison of the box cutoffs of two runs** (Supplement
`sec:two-run-density-operation`, the paragraph before `eq:box-aligned`; an input of
`eq:excess-tests` and `prop:two-run-density-operation`). Let `X` and `Y` be small old components
of the A and B labels, and let the cube tests of the A field `V` on `X ∩ Ω_n^{∼4}` not vanish.
Suppose that

* every B extension of `V'` into `Λ_Y` is, read in A along `e`, an A extension of `V` into `Λ_X`;
* every A plaquette with corners in `X ∖ Ω_n` is a B plaquette with corners in `Y ∖ Ω_k`;
* at every B extension `W` below the upper cutoff `(1 + κ_s)·2ε` at which `W` read in A is
  admissible (plaquettes at most `5ε` in `X`, `U_{n,X}` defined), the A plaquette value in
  `X ∖ Ω_n` exceeds the B value in `Y ∖ Ω_k` by at most `δ·2ε` (the curvature comparison of
  Supplement `cor:core-minimisers-support` and `cor:core-tested`).

Then `χ^B_{n,Λ}` exceeds `χ^A_{n,Λ}` by at most `δ / κ_s`. The admissibility of each such B
extension in A is proved here (`Label.IsSmallOld.isFreeDefined_cast_of_plaqTestValue_lt`), with
the A cube tests on the collar. For an additive `C ε_n L^{-κ n}` in the source take
`δ = (C/2) L^{-κ n}`. -/
theorem posPart_boxTestFactor_sub_boxTestFactor_le (P : CubeTestParams C G)
    (P' : CubeTestParams D G) (u : TransportRule G C.toScales) (v : TransportRule G D.toScales)
    (V : GField G (C.cellNum n)) (V' : GField G (D.cellNum k)) (e : D.cellNum k = C.cellNum n)
    (κ ε B₃ : ℝ) (δ : ℝ≥0) (hX : a.IsSmallOld Q X) (hY : b.IsSmallOld Q' Y)
    (hP : P.ParameterBounds) (hP' : P'.ParameterBounds) (hR : 7 ≤ C.R n) (hR' : 3 ≤ D.R k)
    (hκ : 0 < κ) (hκ' : κ ≤ 1 / 4) (hε : 0 < ε) (hε₁ : 5 * ε ≤ P.a₁v)
    (H : (P.freeSeq n a.ord_le ((C.pi n a.ord_le).unionSites X)).MinimiserUniquenessHyp P.hr
      ((C.pi n a.ord_le).unionSites X) P.hG P.a₀v P.a₁v B₃)
    (ht : P.testProduct n a.ord_le κ (ENNReal.ofReal ε)
      ((C.pi n a.ord_le).unionSites X ∩ (C.r n a.ord_le).unionSites
        (Cubes.enlargeIter 4 ((C.r n a.ord_le).inner (a.Ω n)))) V ≠ 0)
    (hext : ∀ W ∈ GField.extensions (D.bondsMeeting k b.ord_le (b.treatedBox Q' Y)) V',
      W.cast e ∈ GField.extensions (C.bondsMeeting n a.ord_le (a.treatedBox Q X)) V)
    (hT : ∀ (x : Site (D.cellNum k)) (μ ν : Fin 4), μ < ν →
      DomainSeq.plaqCornerSites n a.ord_le (x.cast e, μ, ν) ⊆
          (C.pi n a.ord_le).unionSites X \ a.Ω n →
        DomainSeq.plaqCornerSites k b.ord_le (x, μ, ν) ⊆
          (D.pi k b.ord_le).unionSites Y \ b.Ω k)
    (hcmp : ∀ W ∈ GField.extensions (D.bondsMeeting k b.ord_le (b.treatedBox Q' Y)) V',
      P'.IsFreeDefined v k b.ord_le ((D.pi k b.ord_le).unionSites Y) W →
      D.plaqTestValue k ((D.pi k b.ord_le).unionSites Y \ b.Ω k)
          (P'.freeMinimiser v k b.ord_le ((D.pi k b.ord_le).unionSites Y) W) <
        (1 + ENNReal.ofReal κ) * ENNReal.ofReal (2 * ε) →
      C.PlaqSmallOn n a.ord_le ((C.pi n a.ord_le).unionSites X) (5 * ε) (W.cast e) →
      P.IsFreeDefined u n a.ord_le ((C.pi n a.ord_le).unionSites X) (W.cast e) →
      C.plaqValue n ((C.pi n a.ord_le).unionSites X \ a.Ω n)
          (P.freeMinimiser u n a.ord_le ((C.pi n a.ord_le).unionSites X) (W.cast e)) ≤
        D.plaqValue k ((D.pi k b.ord_le).unionSites Y \ b.Ω k)
          (P'.freeMinimiser v k b.ord_le ((D.pi k b.ord_le).unionSites Y) W) + δ * (2 * ε)) :
    (P'.boxTestFactor v k b.ord_le ((D.pi k b.ord_le).unionSites Y) (b.treatedBox Q' Y) κ ε
        ((D.pi k b.ord_le).unionSites Y \ b.Ω k) V' -
      P.boxTestFactor u n a.ord_le ((C.pi n a.ord_le).unionSites X) (a.treatedBox Q X) κ ε
        ((C.pi n a.ord_le).unionSites X \ a.Ω n) V)⁺ ≤ δ / κ := by
  refine posPart_boxTestFactor_sub_le hκ hε fun W hW hdef hlt ↦ ?_
  have he := hext W hW
  have hs := hX.plaqSmallOn_cast_of_plaqTestValue_lt hY hP hP' hR hR' hκ hκ' hε ht he hT hdef hlt
  have hdefA : P.IsFreeDefined u n a.ord_le _ (W.cast e) :=
    hX.isFreeDefined_cast_of_plaqTestValue_lt hY H hε₁ hP hP' hR hR' hκ hκ' hε ht he hT hdef hlt
  refine (boxTest_le he hdefA).trans ?_
  rw [CubeSystem.plaqTestValue, CubeSystem.plaqTestValue,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul δ.coe_nonneg,
    ← ENNReal.ofReal_add (CubeSystem.plaqValue_nonneg ..) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hcmp W hW hdef hlt hs hdefA)

end CubeTestParams

end CoreLean.WilsonLoop
