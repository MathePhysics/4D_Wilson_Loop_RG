module

public import CoreLean.RetainedUnitCircSum

@[expose] public section

/-! # `thm:unit-lattice`(i), step 4: `eq:unit-circulations` in the variables of the conclusion

With `θ = 1/8`, `A = a₀A'` and the weight `ω(x) = L^{-2j(x)}` of the layers of the old sequence, which is at least
`L^{-2n}` everywhere since the old sequence has no domain of an index above `n` (`sc_oldSeq_le_n`), `Pcirc_le`
becomes `P_circ/2 ≤ (81/64)re⟨D_UA', D_UA'⟩ + Kt'²‖a⁻¹A'‖²` (`Pcirc_wnorm`). -/

open Finset
open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean
namespace RetainedUnit

open MultiscaleAverages AxialStraightLattice AxialReference SFLocality BoxGeometry RegularAverages SFCov
  LatticePaths AverageHolo RelativeAverage BlockPaths

variable {N : ℕ}

section SeqDomPart

variable (S : Lattices.SeqDom)

set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "hh" => SequenceAverages.hS S

/-- `omegaL_wnorm` for the old sequence, the sum being over the sites of the torus of `S`. -/
lemma omegaL_wnorm_old (n : ℕ) (A : Form1 N NF) :
    ∑ x : Site NF, ∑ ν, omegaL (oldSeq S n) x * ‖(((SequenceAverages.a0 S : ℝ) : ℂ) • A) ν x‖ ^ 2 ≤
      N * wnorm (oldSeq S n) A := omegaL_wnorm (oldSeq S n) A

/-- The weight of the layers of the old sequence is at least `L^{-2n}`. -/
lemma omegaL_ge (n : ℕ) (x : Site NF) : (((S.L : ℝ) ^ n) ^ 2)⁻¹ ≤ omegaL (oldSeq S n) x := by
  unfold omegaL
  change (((S.L : ℝ) ^ n) ^ 2)⁻¹ ≤ (((S.L : ℝ) ^ (oldSeq S n).toDomSeq.sc x) ^ 2)⁻¹
  have h1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have h2 : ((S.L : ℝ) ^ (oldSeq S n).toDomSeq.sc x) ^ 2 ≤ ((S.L : ℝ) ^ n) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ h1 (sc_oldSeq_le_n S n x)) 2
  exact inv_anti₀ (by positivity) h2

/-- **`eq:unit-circulations` in the form of the conclusion** (step 4 of `thm:unit-lattice`(i)): with `θ = 1/8`,
`A = a₀A'`, `U` unitary and `A'` Hermitian, under the gauges of the plaquettes of `PsetC` and `QGood1` at their
bonds, `P_circ/2 ≤ (81/64)re⟨D_UA', D_UA'⟩ + Kt'²‖a⁻¹A'‖²`, the last norm that of the old sequence. -/
theorem Pcirc_wnorm [NeZero N] (h : ℕ) (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (hh1 : 1 ≤ h) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ S : Lattices.SeqDom, SequenceAverages.hS S = h →
      ∀ n, n < S.k → (∀ l, 4 * hh + 4 ≤ nn hh S.mT S.k l) →
      ∀ (U : Config N NF) (A' : Form1 N NF) (B : Form1 N (nn hh S.mT S.k n))
        (X : Pl hh S.mT S.k n → Form1 N NF) (w : Pl hh S.mT S.k n → Site NF → (Matrix (Fin N) (Fin N) ℂ)ˣ)
        (t' : ℝ),
      (∀ μ x, ((U μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ) →
      (∀ μ x, (A' μ x)ᴴ = A' μ x) →
      (∀ p ∈ PsetC S n, ∀ κ z, PlaqBond p.1 p.2.1 p.2.2 κ z →
        B κ z = Bq hh S.mT S.k U n (((SequenceAverages.a0 S : ℝ) : ℂ) • A') κ z) →
      (∀ p ∈ PsetC S n, ∀ x, w p x ∈ G.carrier) →
      (∀ p ∈ PsetC S n, ∀ κ z, PlaqBond p.1 p.2.1 p.2.2 κ z →
        RegionExpX hh S.mT S.k n (U.gauge (w p)) (X p) t' κ z ∧ QGood1 hh S.mT S.k U n κ z) →
      (∀ p ∈ PsetC S n, ∀ q : Pl hh S.mT S.k 0, wLoc hh S.mT S.k n p q ≠ 0 →
        U.gauge (w p) q.1 q.2.2 = moveC (oneC (N := N)) (X p) q.1 q.2.2 ∧
        U.gauge (w p) q.2.1 q.2.2 = moveC (oneC (N := N)) (X p) q.2.1 q.2.2 ∧
        ‖X p q.1 q.2.2‖ ≤ t' * ((S.L : ℝ) ^ n)⁻¹ ∧ ‖X p q.2.1 q.2.2‖ ≤ t' * ((S.L : ℝ) ^ n)⁻¹) →
      0 ≤ t' → t' ≤ c →
      Pcirc S n (Vq hh S.mT S.k U n) B / 2 ≤
        (81 / 64) * (pair2 (PairConcrete.aC S) (D1 (PairConcrete.aC S) U A') (D1 (PairConcrete.aC S) U A')).re +
          K * t' ^ 2 * wnorm (oldSeq S n) A' := by
  obtain ⟨c, K, hc, hK, hpc0⟩ := Pcirc_le h G hGc hN hh1
  refine ⟨c, 4 * N * K, hc, by positivity, ?_⟩
  intro S hSh n hnk hn U A' B X w t' hU hA hBA hw hyp4 hypQ ht0 htc
  have hpc := hpc0 S hSh
  have ha : PairConcrete.aC S ≠ 0 := PairConcrete.aC_ne S
  have h := hpc n hnk.le hn (PairConcrete.aC S) ha U (((SequenceAverages.a0 S : ℝ) : ℂ) • A') B X w t' (1 / 8)
    (omegaL (oldSeq S n)) hBA hw (fun x => omegaL_nonneg (oldSeq S n) x) hyp4
    (fun p hp q hq => by
      obtain ⟨g1, g2, x1, x2⟩ := hypQ p hp q hq
      exact ⟨g1, g2, x1, x2, omegaL_ge S n _, omegaL_ge S n _⟩)
    (fun p hp κ z hb x hx => omegaL_ge S n x) ht0 htc (by norm_num) (by norm_num)
  have hX := sum_hs2_D1 (SequenceAverages.a0 S) U hU A' hA
  have hθ : (1 + (1 / 8 : ℝ)) ^ 2 = 81 / 64 := by norm_num
  rw [hθ] at h
  have hsum : ∑ q : Pl hh S.mT S.k 0, hs2 (PairConcrete.aC S • D1 (PairConcrete.aC S) U
      (((SequenceAverages.a0 S : ℝ) : ℂ) • A') q.1 q.2.1 q.2.2) =
      2 * (pair2 (PairConcrete.aC S) (D1 (PairConcrete.aC S) U A') (D1 (PairConcrete.aC S) U A')).re := hX
  rw [hsum] at h
  have hW' := omegaL_wnorm_old S n A'
  have hKt : 0 ≤ K * (1 / 8 : ℝ)⁻¹ * t' ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hW' hKt
  have e : K * (1 / 8 : ℝ)⁻¹ * t' ^ 2 * (N * wnorm (oldSeq S n) A') =
      2 * (4 * N * K * t' ^ 2 * wnorm (oldSeq S n) A') := by ring
  linarith

end SeqDomPart

end RetainedUnit
end CoreLean
