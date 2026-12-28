module

public import CoreLean.RetainedUnitForm
public import CoreLean.RetainedMinimalSequence
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # The number of the Jacobian terms with a given union

`lem:remainder-local`(iii): "the bound of `𝐕_J` follows from those of `J_c` and `J_b` …, at most `C` terms having a
given union `Y` of at most `2⁴` cubes. In summing the Jacobian terms for `Y` allow `CM⁴` bonds". A cell of side
`L^m a_n` on the lattice of that spacing contains `(L^m)⁴` points of the layer `n` (`block_ncard`, `L` odd), and the
points of distinct sites are distinct, so the cells of `Y` contain the points of at most `#(Y)(L^m)⁴` sites
(`card_sites_cells`). A term whose union is the set of cells carrying the `½Ma_n`-ball about its point has its point in
the union; the terms `J_c` are indexed through their central bonds `cb(c)` (`cb_injective`), so at most
`2·4·#(Y)(L^m)⁴` terms have the union `Y` (`card_terms_le`).
* `card_sites_cells`, `card_terms_le`. -/

open scoped Classical
open Finset

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom RetainedGauge SequenceAverages SequenceIndex MultiscaleAverages

/-- **The cells of `Y` contain the points of at most `#(Y)(L^m)⁴` sites of the layer `n`.** -/
theorem card_sites_cells (S : SeqDom) {m n : ℕ} (hmn : m + n ≤ S.mT + S.k) (hn : n ≤ S.k)
    (Y : Finset (Tor (ellT S.L S.mT)))
    (hY : ∀ c ∈ Y, c ∈ Lat (ellT S.L S.mT) (((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n)) :
    (univ.filter fun z : Site (nn (hS S) S.mT S.k n) =>
      levelPoint S n z ∈ ⋃ c ∈ (Y : Set (Tor (ellT S.L S.mT))), cell (((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n) c).card ≤
      Y.card * (S.L ^ m) ^ 4 := by
  set a := ((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n with had
  have hsub : (univ.filter fun z : Site (nn (hS S) S.mT S.k n) =>
      levelPoint S n z ∈ ⋃ c ∈ (Y : Set (Tor (ellT S.L S.mT))), cell a c) ⊆
      Y.biUnion fun c => univ.filter fun z : Site (nn (hS S) S.mT S.k n) => levelPoint S n z ∈ cell a c := by
    intro z hz
    obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.1 (mem_filter.1 hz).2
    exact mem_biUnion.2 ⟨c, hc, mem_filter.2 ⟨mem_univ _, hzc⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun c hc => ?_
  -- the lattice points of the layer `n` in a cell
  have han : 0 < sp S.L S.k n := Lattices.sp_pos (k := S.k) S.Lpos n
  obtain ⟨H, hH⟩ : ∃ H, S.L ^ m = 2 * H + 1 := S.L_odd.pow
  have hM : 0 < 2 * S.L ^ (S.mT + S.k - n) := by have := S.Lpos; positivity
  have hp : ellT S.L S.mT = ((2 * S.L ^ (S.mT + S.k - n) : ℕ) : ℝ) * sp S.L S.k n := by
    have := RetainedSmallField.ellT_eq_gridSide S (m := 0) (j := n) (by omega)
    simpa [RetainedSmallField.gridSide] using this
  have ha : a = ((2 * H + 1 : ℕ) : ℝ) * sp S.L S.k n := by rw [had, hH]
  have hHM : 2 * H + 1 ≤ 2 * S.L ^ (S.mT + S.k - n) := by
    rw [← hH]
    have : S.L ^ m ≤ S.L ^ (S.mT + S.k - n) := Nat.pow_le_pow_right S.Lpos (by omega)
    omega
  have hca : c ∈ Lat (ellT S.L S.mT) a := hY c hc
  have hcard := block_ncard han hM hp ha hHM hca
  set P := Lat (ellT S.L S.mT) (sp S.L S.k n) ∩ cell a c with hPd
  have hfin : P.Finite := Set.finite_of_ncard_pos (by rw [hcard]; positivity)
  have hinj := levelPoint_injective S hn
  have himg : ((univ.filter fun z : Site (nn (hS S) S.mT S.k n) => levelPoint S n z ∈ cell a c).image
      (levelPoint S n) : Set (Tor (ellT S.L S.mT))) ⊆ P := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := mem_image.1 (mem_coe.1 hw)
    exact ⟨levelPoint_mem_lattice S hn z, (mem_filter.1 hz).2⟩
  have h1 := Set.ncard_le_ncard himg hfin
  rw [Set.ncard_coe_finset, card_image_of_injective _ hinj, hcard, ← hH] at h1
  simpa using h1


/-- **The point of a Jacobian term**: of the central bond of `c`, or of `b`. -/
def termPoint (S : SeqDom) (n : ℕ) :
    (Fin 4 × CoarseL (hS S) S.mT S.k n) ⊕ (Fin 4 × FineL (hS S) S.mT S.k n) → Tor (ellT S.L S.mT)
  | Sum.inl c => levelPoint S n (cb (hS S) S.mT S.k n c).2
  | Sum.inr b => levelPoint S n b.2

/-- **At most `8#(Y)(L^m)⁴` Jacobian terms have their points in the cells of `Y`.** -/
theorem card_terms_le (S : SeqDom) {m n : ℕ} (hmn : m + n ≤ S.mT + S.k) (hn : n < S.k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (Y : Finset (Tor (ellT S.L S.mT)))
    (hY : ∀ c ∈ Y, c ∈ Lat (ellT S.L S.mT) (((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n)) :
    ((cset.disjSum bset).filter fun r => termPoint S n r ∈
      ⋃ c ∈ (Y : Set (Tor (ellT S.L S.mT))), cell (((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n) c).card ≤
      8 * (Y.card * (S.L ^ m) ^ 4) := by
  set T := univ.filter fun z : Site (nn (hS S) S.mT S.k n) =>
    levelPoint S n z ∈ ⋃ c ∈ (Y : Set (Tor (ellT S.L S.mT))), cell (((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n) c with hTd
  have hT : T.card ≤ Y.card * (S.L ^ m) ^ 4 := card_sites_cells S hmn hn.le Y hY
  set f : (Fin 4 × CoarseL (hS S) S.mT S.k n) ⊕ (Fin 4 × FineL (hS S) S.mT S.k n) →
      (Fin 4 × Site (nn (hS S) S.mT S.k n)) × Bool :=
    fun r => (Sum.elim (fun c => cb (hS S) S.mT S.k n c) id r, r.isLeft) with hfd
  have hmaps : ∀ r ∈ (cset.disjSum bset).filter (fun r => termPoint S n r ∈
      ⋃ c ∈ (Y : Set (Tor (ellT S.L S.mT))), cell (((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n) c),
      f r ∈ ((univ : Finset (Fin 4)) ×ˢ T) ×ˢ (univ : Finset Bool) := by
    intro r hr
    have hp := (mem_filter.1 hr).2
    rcases r with c | b
    · exact mem_product.2 ⟨mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, hp⟩⟩, mem_univ _⟩
    · exact mem_product.2 ⟨mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, hp⟩⟩, mem_univ _⟩
  have hinj : Set.InjOn f ((cset.disjSum bset).filter (fun r => termPoint S n r ∈
      ⋃ c ∈ (Y : Set (Tor (ellT S.L S.mT))), cell (((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n) c) : Set _) := by
    intro r _ r' _ he
    rcases r with c | b <;> rcases r' with c' | b'
    · exact congrArg Sum.inl (cb_injective hn (congrArg Prod.fst he))
    · exact absurd (congrArg Prod.snd he) (by simp [hfd])
    · exact absurd (congrArg Prod.snd he) (by simp [hfd])
    · exact congrArg Sum.inr (congrArg Prod.fst he)
  refine (card_le_card_of_injOn f hmaps hinj).trans ?_
  rw [card_product, card_product, card_univ, card_univ, Fintype.card_fin, Fintype.card_bool]
  have := Nat.mul_le_mul_left 8 hT
  linarith only [this]

end RetainedUnit
end CoreLean
