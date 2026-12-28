module

public import CoreLean.RetainedRegularTerms
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.WilsonLoop.Core.RetainedSupportUniv
public import CoreLean.P3B8
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:direct-division` (part 3): the gauge covariance and the locality of the restricted pairs

Proof of `lem:direct-division`: "The current is covariant (Lemma `lem:covariance`). [...] by the invariance of `F`
[...] The restriction of the pair to `X` is formed from the field on the bonds of `X` and, for the current at a bond of
`X`, on the bonds of the plaquettes which contain it; if `ζ_□𝓗_n` vanishes on these, the pair does not depend on
`t_□`."

`(U^u|_X, Ad_uJ(U)|_X) = (U^u|_X, J(U^u)|_X)` for a `G^c`-valued `u` (`currentPair_gauge`, from `current_gauge`), so a
function invariant under the `G`-valued gauge transformations of the pairs takes the same value at the pairs of `U` and
`U^u` (`currentPair_gauge_inv`). The current at the bond `(μ, x)` reads the configuration on the bonds of the plaquettes
which contain `(μ, x)`, those of `p(ν, μ, x)` and `p(ν, μ, x − e_ν)` for `ν ≠ μ` (`nbhd`, `current_local`); hence the
pair of `e^{ia₀𝐀}U` on `X` reads `𝐀` on the union `PB X` of these sets over the bonds of `X` (`pathPair_local`), and
the term of `□` vanishes if `ζ_□H` vanishes there (`term_vanish`).
* `currentPair_gauge`, `currentPair_gauge_inv`, `plaqPos`, `nbhd`, `mem_nbhd_self`, `current_local`, `PB`,
  `pathPair_local`, `term_vanish`. -/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable (S : SeqDom)

omit [NeZero N] in
/-- **The restricted pairs are gauge covariant.** -/
theorem currentPair_gauge (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (hu : ∀ x, u x ∈ G.complexified) :
    gaugePair S u (currentPair S hG X V) = currentPair S hG X (V.gauge u) := by
  classical
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
  · show (pairConfig S (currentPair S hG X V)).gauge u b.val.1 b.val.2 = V.gauge u b.val.1 b.val.2
    simp only [Config.gauge, pairConfig, supportedConfigValue, currentPair, restrictPair, restrictSupport,
      dite_eq_left_of_eq_true (eq_true b.2)]
  · show Ad (u b.val.2) (formValue S X (restrictForm S X (current (aC S) hG V)) b.val.1 b.val.2) =
      current (aC S) hG (V.gauge u) b.val.1 b.val.2
    rw [current_gauge (aC S) hG V hu]
    simp only [formValue, restrictForm, dite_eq_left_of_eq_true (eq_true b.2), AdF1]

omit [NeZero N] in
/-- **The value of an invariant function is the same at `U` and `U^u`.** -/
theorem currentPair_gauge_inv (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (X : Set (Tor (ellT S.L S.mT)))
    {F : PairOn (N := N) S X → ℂ}
    (hinv : ∀ w : Site (SequenceAverages.N0 S) → GLN, (∀ x, w x ∈ G.carrier) → ∀ q, F (gaugePair S w q) = F q)
    (V : Config N (SequenceAverages.N0 S)) {u : Site (SequenceAverages.N0 S) → GLN} (hu : ∀ x, u x ∈ G.carrier) :
    F (currentPair S hG X (V.gauge u)) = F (currentPair S hG X V) := by
  rw [← currentPair_gauge S hG X V u fun x => AverageHolo.carrier_le_complexified G hGc hconn (hu x)]
  exact hinv u hu _

/-- The positive bonds of the plaquette `p(ν, μ, z)`. -/
def plaqPos (ν μ : Fin 4) (z : Site (SequenceAverages.N0 S)) : Set (Fin 4 × Site (SequenceAverages.N0 S)) :=
  {(ν, z), (μ, z + unit _ ν), (ν, z + unit _ μ), (μ, z)}

/-- The bonds of the plaquettes which contain the bond `(μ, x)`. -/
def nbhd (b : Fin 4 × Site (SequenceAverages.N0 S)) : Set (Fin 4 × Site (SequenceAverages.N0 S)) :=
  ⋃ ν ∈ {ν : Fin 4 | ν ≠ b.1}, (plaqPos S ν b.1 b.2 ∪ plaqPos S ν b.1 (b.2 - unit _ ν))

lemma mem_nbhd_self (b : Fin 4 × Site (SequenceAverages.N0 S)) : b ∈ nbhd S b := by
  obtain ⟨ν, hν⟩ : ∃ ν : Fin 4, ν ≠ b.1 := ⟨if b.1 = 0 then 1 else 0, by
    split_ifs with h
    · rw [h]; decide
    · exact fun e => h e.symm⟩
  refine Set.mem_biUnion (x := ν) hν (Or.inl ?_)
  simp [plaqPos]

omit [NeZero N] in
/-- **The current at a bond reads the configuration on the bonds of the plaquettes which contain it.** -/
theorem current_local (hG : G.LieInput) (V V' : Config N (SequenceAverages.N0 S)) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) (h : ∀ c ∈ nbhd S (μ, x), V c.1 c.2 = V' c.1 c.2) :
    current (aC S) hG V μ x = current (aC S) hG V' μ x := by
  have hb : ∀ ν, ν ≠ μ → ∀ c ∈ plaqPos S ν μ x ∪ plaqPos S ν μ (x - unit _ ν), V c.1 c.2 = V' c.1 c.2 :=
    fun ν hν c hc => h c (Set.mem_biUnion (x := ν) hν hc)
  have hplaq : ∀ ν, ν ≠ μ → ∀ z ∈ ({x, x - unit _ ν} : Set (Site (SequenceAverages.N0 S))),
      plaq V ν μ z = plaq V' ν μ z := by
    intro ν hν z hz
    have hz' : ∀ c ∈ plaqPos S ν μ z, V c.1 c.2 = V' c.1 c.2 := fun c hc => by
      rcases hz with rfl | rfl
      · exact hb ν hν c (Or.inl hc)
      · exact hb ν hν c (Or.inr hc)
    rw [plaq_eq, plaq_eq]
    rw [hz' (ν, z) (by simp [plaqPos]), hz' (μ, z + unit _ ν) (by simp [plaqPos]),
      hz' (ν, z + unit _ μ) (by simp [plaqPos]), hz' (μ, z) (by simp [plaqPos])]
  simp only [current, Ds2]
  refine Finset.sum_congr rfl fun ν _ => ?_
  split_ifs with hν
  · simp only [Dbw, curv]
    have hv : V.val ⟨x, ν, false⟩ = V'.val ⟨x, ν, false⟩ := by
      have e : ∀ W : Config N (SequenceAverages.N0 S), W.val ⟨x, ν, false⟩ = (W ν (x - unit _ ν))⁻¹ :=
        fun W => by simp [Config.val]
      rw [e, e, hb ν hν (ν, x - unit _ ν) (Or.inr (by simp [plaqPos]))]
    rw [hv, hplaq ν hν x (by simp), hplaq ν hν (x - unit _ ν) (by simp)]
  · rfl

/-- The bonds of the plaquettes which contain a bond of `X`. -/
def PB (X : Set (Tor (ellT S.L S.mT))) : Set (Fin 4 × Site (SequenceAverages.N0 S)) :=
  ⋃ b ∈ supportBondSet S (fineSet S X), nbhd S b

omit [NeZero N] in
/-- **The pair of a configuration on `X` reads the configuration on `PB X` only.** -/
theorem currentPair_local (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT))) {V V' : Config N (SequenceAverages.N0 S)}
    (h : ∀ c ∈ PB S X, V c.1 c.2 = V' c.1 c.2) : currentPair S hG X V = currentPair S hG X V' := by
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
  · exact h b.val (Set.mem_biUnion (x := b.val) b.2 (mem_nbhd_self S b.val))
  · exact current_local S hG _ _ b.val.1 b.val.2 fun c hc => h c (Set.mem_biUnion (x := b.val) b.2 hc)

omit [NeZero N] in
/-- **The pair of `e^{ia₀𝐀}U` on `X` reads `𝐀` on `PB X` only.** -/
theorem pathPair_local (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    {A A' : Form1 N (SequenceAverages.N0 S)} (h : ∀ c ∈ PB S X, A c.1 c.2 = A' c.1 c.2) :
    currentPair S hG X (expMul (aC S) A U) = currentPair S hG X (expMul (aC S) A' U) := by
  have hE : ∀ c ∈ PB S X, expMul (aC S) A U c.1 c.2 = expMul (aC S) A' U c.1 c.2 := fun c hc => by
    show expU ((Complex.I * aC S) • A c.1 c.2) * U c.1 c.2 = expU ((Complex.I * aC S) • A' c.1 c.2) * U c.1 c.2
    rw [h c hc]
  exact currentPair_local S hG X hE

omit [NeZero N] in
/-- **The term of `□` vanishes if `ζ_□H` vanishes on the bonds of the plaquettes which contain a bond of `X`.** -/
theorem term_vanish (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (F : PairOn (N := N) S X → ℂ) (H : Form1 N (SequenceAverages.N0 S)) (ζ : Site (SequenceAverages.N0 S) → ℝ)
    (h : ∀ c ∈ PB S X, ((ζ c.2 : ℝ) : ℂ) • H c.1 c.2 = 0) (t : ℝ) :
    deriv (fun r : ℝ => F (currentPair S hG X
      (expMul (aC S) (fun μ y => ((t + r * ζ y : ℝ) : ℂ) • H μ y) U))) 0 = 0 := by
  have hc : (fun r : ℝ => F (currentPair S hG X (expMul (aC S) (fun μ y => ((t + r * ζ y : ℝ) : ℂ) • H μ y) U))) =
      fun _ => F (currentPair S hG X (expMul (aC S) (fun μ y => ((t : ℝ) : ℂ) • H μ y) U)) := by
    funext r
    congr 1
    refine pathPair_local S hG X U fun c hc => ?_
    have := h c hc
    push_cast
    rw [add_smul, mul_smul, this, smul_zero, add_zero]
  rw [hc, deriv_const]

end RetainedSmallField
end CoreLean

end
