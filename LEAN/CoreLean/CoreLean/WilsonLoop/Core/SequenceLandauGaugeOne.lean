module

public import CoreLean.WilsonLoop.Core.SequenceOperatorsAtOne
public import CoreLean.WilsonLoop.Core.SequenceTruncate
public import CoreLean.WilsonLoop.Core.TorusDeterminingSet
public import CoreLean.WilsonLoop.Lattice.SpacingHomogeneity

/-!
# The linearised Landau gauge at the trivial configuration is orthogonality to `Δ(ker Q')`

The operator `R = 1 - G'Q'^*(Q'G'²Q'^*)⁻¹Q'G'` of Core `def:operators`(iii) is the orthogonal
projection onto `Δ(ker Q')`: it fixes `Δμ` for the compressed `μ` with `Q'μ = 0`
(`SequenceOperators.Rs_one_apply_Ds1L_D0L_of_Qpseq_eq_zero`) and is symmetric for the pairing of the
`0`-forms (`SequenceSymmetry.Rs_symm`).  So at the trivial configuration, for every sequence of
domains, `R(1)λ = 0` makes `λ` orthogonal to `Δ(1)μ` for every such `μ`
(`SequenceOperators.pairForm0_Ds1L_D0L_eq_zero_of_Rs_eq_zero`), and a form `A` in the Landau gauge
of `1`, `R(1)D^*(1)A = 0` (`RetainedGauge.InLandauGauge`), has `D^*(1)A` orthogonal to
`Δ(1)(ker Q'(1))` (`RetainedGauge.InLandauGauge.pairForm0_Ds1L_D0L_eq_zero`), also at the
spacing `1` (`RetainedGauge.InLandauGauge.pair0_Ds1L_D0L_eq_zero`).

On the torus sequence `𝕋 = Ω_1 = ⋯ = Ω_p` the points of the determining set `𝐁` all have the scale
`p` (`DomainSeq.torus_bpt_scale`), so `Q'(U)` vanishes on the `0`-forms which `Q'_p(U)`
annihilates (`DomainSeq.Qpseq_torus_eq_zero`).

## Main statements

* `CoreLean.SequenceOperators.pairForm0_Ds1L_D0L_eq_zero_of_Rs_eq_zero`: `R(1)λ = 0` gives
  `⟨λ, D^*Dμ⟩ = 0` for the compressed `μ` with `Q'(1)μ = 0`.
* `CoreLean.RetainedGauge.InLandauGauge.pairForm0_Ds1L_D0L_eq_zero`: the same for `λ = D^*(1)A`,
  `A` in the Landau gauge of `1`; `RetainedGauge.InLandauGauge.pair0_Ds1L_D0L_eq_zero` at the
  spacing `1`.
* `CoreLean.WilsonLoop.DomainSeq.Qpseq_torus_eq_zero`: `Q'_p(U)λ = 0` gives `Q'(U)λ = 0` on the
  torus sequence of the scale `p`.

## References

* Core `def:operators`(iii), `def:landau-gauge`, `def:sequence`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

open Lattices SequenceIndex SequenceAverages SequenceOperators CompressedInverse

namespace SequenceOperators

variable [NeZero N] (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
  {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ} {aa : ℝ}

/-- **`R(1)λ = 0` puts `λ` orthogonal to `Δ(ker Q'(1))`** (Core `def:operators`(iii): `R` is the
orthogonal projection onto `Δ(ker Q')`), for every sequence, `log 1 = 0` and `𝖺 > 0`:
`⟨λ, D^*Dμ⟩ = 0` for every compressed `μ` with `Q'(1)μ = 0`.  `R(1)` fixes `D^*Dμ`
(`Rs_one_apply_Ds1L_D0L_of_Qpseq_eq_zero`) and is symmetric (`SequenceSymmetry.Rs_symm`), the
inverses existing at `1` (`isUnit_ckern_deltaP_one`, `isUnit_ckern_mop_one`), so
`⟨λ, D^*Dμ⟩ = ⟨R(1)λ, D^*Dμ⟩ = 0`. -/
theorem pairForm0_Ds1L_D0L_eq_zero_of_Rs_eq_zero (hlog : log 1 = 0) (ha : 0 < aa)
    {l m : Form0 N (SequenceAverages.N0 S)} (hR : Rs S hG inN log 1 aa Set.univ l = 0)
    (hm : piF0 hG Set.univ m = m) (hQm : Qpseq S inN log 1 m = 0) :
    pairForm0 ((SequenceAverages.a0 S : ℝ) : ℂ) l
        (Ds1L ((SequenceAverages.a0 S : ℝ) : ℂ) 1 (D0L ((SequenceAverages.a0 S : ℝ) : ℂ) 1 m)) =
      0 := by
  have hK := isUnit_ckern_deltaP_one S hG hlog ha (inN := inN)
  rw [← Rs_one_apply_Ds1L_D0L_of_Qpseq_eq_zero S hG hK hm hQm,
    ← SequenceSymmetry.Rs_symm S hG ⟨inN, log, 1, 0, aa, Set.univ⟩ hK
      (isUnit_ckern_mop_one S hG hlog ha), hR, map_zero, LinearMap.zero_apply]

end SequenceOperators

namespace RetainedGauge

variable [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
  {A : Form1 N (SequenceAverages.N0 S)}

/-- **A form in the Landau gauge of `1` has `D^*(1)A` orthogonal to `Δ(1)(ker Q'(1))`** (Core
`def:landau-gauge`, `def:operators`(iii)): `⟨D^*A, D^*Dμ⟩ = 0` for every compressed `μ` with
`Q'(1)μ = 0`, on the whole torus (`SequenceOperators.pairForm0_Ds1L_D0L_eq_zero_of_Rs_eq_zero`,
`SFBounds.RsD_univ`). -/
theorem InLandauGauge.pairForm0_Ds1L_D0L_eq_zero
    (hA : InLandauGauge S hG Set.univ RelativeAverage.oneC A)
    {m : Form0 N (SequenceAverages.N0 S)} (hm : piF0 hG Set.univ m = m)
    (hQm : Qpseq S (fun _ ↦ True)
      (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) 1 m = 0) :
    pairForm0 (PairConcrete.aC S) (Ds1L (PairConcrete.aC S) 1 A)
        (Ds1L (PairConcrete.aC S) 1 (D0L (PairConcrete.aC S) 1 m)) = 0 := by
  have hR := hA
  rw [InLandauGauge, Set.preimage_univ, SFBounds.RsD_univ] at hR
  exact pairForm0_Ds1L_D0L_eq_zero_of_Rs_eq_zero S hG (by simpa using CoreLean.LogM_one)
    one_pos hR hm hQm

/-- **A form in the Landau gauge of `1` has `D^*(1)A` orthogonal to `Δ(1)(ker Q'(1))` at the
spacing `1`**: the pairing and the differences are homogeneous in the spacing
(`SequenceOperators.pairForm0_mul_spacing`, `SequenceOperators.D0L_mul_spacing`,
`SequenceOperators.Ds1L_mul_spacing`), so the orthogonality at the spacing `a₀`
(`InLandauGauge.pairForm0_Ds1L_D0L_eq_zero`) is that at the spacing `1`. -/
theorem InLandauGauge.pair0_Ds1L_D0L_eq_zero
    (hA : InLandauGauge S hG Set.univ RelativeAverage.oneC A)
    {m : Form0 N (SequenceAverages.N0 S)} (hm : piF0 hG Set.univ m = m)
    (hQm : Qpseq S (fun _ ↦ True)
      (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) 1 m = 0) :
    pair0 1 (Ds1L 1 1 A) (Ds1L 1 1 (D0L 1 1 m)) = 0 := by
  have h := hA.pairForm0_Ds1L_D0L_eq_zero hm hQm
  have ha := PairConcrete.aC_ne S
  have hP := pairForm0_mul_spacing (N := N) (n := SequenceAverages.N0 S) (PairConcrete.aC S) 1
  have hD := D0L_mul_spacing (PairConcrete.aC S) 1 (1 : Config N (SequenceAverages.N0 S))
  have hDs := Ds1L_mul_spacing (PairConcrete.aC S) 1 (1 : Config N (SequenceAverages.N0 S))
  rw [mul_one] at hP hD hDs
  rw [hP, hD, hDs] at h
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, mul_eq_zero, inv_eq_zero, ha,
    pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, false_or] at h
  exact h

end RetainedGauge

namespace WilsonLoop.DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {p : ℕ} {hp : p ≤ S.k}

/-- **On the torus sequence `Q'(U)` vanishes where `Q'_p(U)` does**: every point of `𝐁` has the
scale `p` (`torus_bpt_scale`), where `Q'(U)` reads `Q'_p(U)` (`SequenceOperators.Qpseq_apply`). -/
theorem Qpseq_torus_eq_zero {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
    {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}
    {U : Config N (SequenceAverages.N0 (torus S e he R p hp).toSeqDom)}
    {l : Form0 N (SequenceAverages.N0 (torus S e he R p hp).toSeqDom)}
    (h : Qpcomp (hS (torus S e he R p hp).toSeqDom) S.mT S.k inN log U p l = 0) :
    Qpseq (torus S e he R p hp).toSeqDom inN log U l = 0 := by
  funext y
  obtain ⟨⟨j, q⟩, hq⟩ := y
  obtain rfl : j = p := torus_bpt_scale ⟨⟨j, q⟩, hq⟩
  change Qpcomp _ _ _ inN log U j l _ = 0
  exact congrFun h _

end WilsonLoop.DomainSeq

end CoreLean
