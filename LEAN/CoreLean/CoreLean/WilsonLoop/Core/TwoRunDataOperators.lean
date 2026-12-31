module

public import CoreLean.WalkSmall
public import CoreLean.WalkBlockDirichlet
public import CoreLean.WilsonLoop.Core.TwoRunAverages
public import CoreLean.WilsonLoop.Core.TwoRunSequence

/-!
# Scalar and data operators of two local sequences

## Main statement

* `exists_two_run_data_bounds` states the scalar Galerkin and data inverse bounds
  at a shared cube, with constants chosen uniformly before the cube and the fields.

## Implementation notes

The local sequence is extended to the whole torus at index zero. The Dirichlet
cut for A is the first positive domain of B, as required by [WL] `eq:shared-shells`.
The inverse on sites is the extension of `blockInvD` by zero. We compare its entries
at the same torus points, so no choice of an inverse coordinate map is needed.

## References

* Supplement `def:two-local-sequences`, `prop:data-operators`(i), (iii).
* Core `def:walk-cubes`, `thm:walks`, [WL] `eq:shared-shells`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices WalkLocal MultiscaleAverages SequenceOperators
  SmallFieldBlocks SFBounds Real

/-- Supplement `eq:scalar-galerkin-bound` and `eq:data-defect-core`. The thresholds
for Core `thm:walks` and the common rate precede the choice of `β`. We use powers
`M₀ = L^m`, `R₀M₀ = L^e` and `M = L^d`, as in Core `def:walk-cubes`. -/
theorem exists_two_run_data_bounds {N : ℕ} [NeZero N] (G : GaugeGroup N)
    [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ R₀ : ℕ) (α δ : ℝ), 0 < α ∧ δ ∈ Set.Ioc (0 : ℝ) 1 ∧
    ∀ β : ℝ, 0 < β → β < 1 → ∃ F C : ℝ, 0 < F ∧ 0 < C ∧
    ∀ (S : Scales), S.L = L → ∀ (d R : ℕ) [NeZero R] (hd : d ≤ S.mT)
      (D : DomainSeq S d hd R) (e m : ℕ) (hme : m + 1 ≤ e) (hed : e + 1 ≤ d),
      m₀ ≤ m → e₀ ≤ e → d₀ ≤ d → R₀ ≤ R → 10 * L ^ d < L ^ S.mT →
    ∀ (j : ℕ) (hj : j ≤ S.k), 0 < j → ∀ (c : Tor (ellT S.L S.mT))
      (A : LocalSpec D.toSeqDom) (B : LocalSpec (D.shift S.isShift_succ).toSeqDom),
      A = cubeSpec D.toSeqDom e m 0 hme hed j hj c →
      B = cubeSpec (D.shift S.isShift_succ).toSeqDom e m 0 hme hed (j + 1)
        (Nat.succ_le_succ hj) c →
      A.toSeqDom.toContSeq.r1 (1 / 3) (δ / 81) ≤ (L : ℝ) ^ e →
      2 ^ 10 * Real.log L ≤ δ * (L : ℝ) ^ e →
    ∀ (DA : Set (Site (SequenceAverages.N0 A.toSeqDom)))
      (DB : Set (Site (SequenceAverages.N0 B.toSeqDom))),
      DA = A.toSeqDom.ef ⁻¹' B.toSeqDom.Ω 1 →
      DB = B.toSeqDom.ef ⁻¹' B.tgt 0 →
    ∀ (U : Config N (SequenceAverages.N0 B.toSeqDom))
      (V : Config N (SequenceAverages.N0 A.toSeqDom)),
      V = firstAverage (fun _ ↦ True) (fun W ↦ LogM W.val) U →
      SmallOn G D.toSeqDom j (tcube D.toSeqDom j c 9) V α 0 →
      SmallOn G (D.shift S.isShift_succ).toSeqDom (j + 1)
        (tcube (D.shift S.isShift_succ).toSeqDom (j + 1) c 9) U α 0 →
    ∀ y ∈ BD A.toSeqDom DA,
      (∀ w ∈ BD B.toSeqDom DB, ∀ g : Form0 N (SequenceAverages.N0 B.toSeqDom),
        Function.support g ⊆ ↑(Blk B.toSeqDom.toDomSeq (B.toSeqDom.toDomSeq.sc w) w) →
        ∀ x ∈ Blk A.toSeqDom.toDomSeq (A.toSeqDom.toDomSeq.sc y) y,
          ‖firstQp U (Gp B.toSeqDom hG (fun _ ↦ True) (fun W ↦ LogM W.val) U 1 DB g) x -
            Gp A.toSeqDom hG (fun _ ↦ True) (fun W ↦ LogM W.val) V 1 DA
              (DA.indicator (firstQp U g)) x‖ ≤
          F * (L : ℝ) ^ (-β * A.toSeqDom.toDomSeq.sc y) *
            sp S.L S.k (A.toSeqDom.toDomSeq.sc y) ^ 2 *
            exp (-(δ / 3 * A.toSeqDom.toContSeq.dd (A.toSeqDom.ef y) (B.toSeqDom.ef w))) *
            ‖g‖) ∧
      ∀ z ∈ BD A.toSeqDom DA, ∀ u v, B.toSeqDom.ef u = A.toSeqDom.ef y →
        B.toSeqDom.ef v = A.toSeqDom.ef z → ∀ Z : Matrix (Fin N) (Fin N) ℂ,
          ‖blockSiteInverse hG B.toSeqDom DB U (Pi.single v Z) u -
            blockSiteInverse hG A.toSeqDom DA V (Pi.single z Z) y‖ ≤
          C * (L : ℝ) ^ (-β * (min (A.toSeqDom.toDomSeq.sc y) (A.toSeqDom.toDomSeq.sc z) : ℕ)) /
            sp S.L S.k (A.toSeqDom.toDomSeq.sc y) ^ 4 *
            exp (-(δ / 27 * A.toSeqDom.dF y z)) * ‖Z‖ := by
  sorry

end CoreLean.WilsonLoop
